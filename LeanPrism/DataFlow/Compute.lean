import Lean
import Lean.Meta.Basic
import LeanPrism.Protocol
import LeanPrism.Graph
import LeanPrism.SearchExpression
import LeanPrism.Logging
import LeanPrism.NameUtils
import LeanPrism.DataFlow.Types
import LeanPrism.SemanticTableau.Builder

open Lean Elab Server Meta
open LeanPrism (getBlockNameFromContext getBlockKind)
open LeanPrism.SearchExpression (CollectedTerm DagContext BinderCache collectTermsPositionsAndBinders findOutermostTerm findCurrentNodeId ppExprStr)
open LeanPrism.DataFlow
open LeanPrism.SemanticTableau (DiagnosticsArray extractDiagnosticsForRange)
open LeanPrism.SemanticTableau.InfoTreeParser (SourceRange)

namespace LeanPrism.DataFlow

private def maxTraverseDepth : Nat := 20

def extendContext (lctx : LocalContext) (binders : Array EnclosingBinder)
    : MetaM (LocalContext × Array Expr) :=
  binders.foldlM (init := (lctx, #[])) fun (ctx, fvs) binder => do
    let fvarId ← mkFreshFVarId
    return (ctx.mkLocalDecl fvarId binder.name binder.type, fvs.push (.fvar fvarId))

structure TraversedNode where
  node : RuleNode
  depth : Nat
  parentIdx : Option Nat
  binders : Array EnclosingBinder
  lctx : LocalContext
  sourcePos : Option (Nat × Option Nat) := none

private def toAbsoluteParent (node : RuleNode) (baseOffset : Nat) (inheritedParent : Option Nat) : Option Nat :=
  node.parentIndex.map (· + baseOffset) |>.orElse fun _ => inheritedParent

partial def traverseExpr (lctx : LocalContext) (e : Expr) (stx? : Option Syntax) (depth : Nat) (baseOffset : Nat)
    (inheritedParent : Option Nat := none) (binders : Array EnclosingBinder := #[])
    : MetaM (List TraversedNode) := do
  if depth >= maxTraverseDepth then return []
  let applicableRules ← registry.findApplicableRules e
  let mut result? : Option DecomposeResult := none
  for rule in applicableRules do
    if let some r ← rule.run e lctx stx? then
      result? := some r
      break
  let some result := result? | return []

  let allBinders := binders ++ result.nodeBinders
  let (extLctx, _) ← extendContext lctx allBinders
  let nodes := result.nodes.toList.map fun node =>
    let nodePos := node.patternSyntax.bind fun stx =>
      match stx.getPos?, stx.getTailPos? with
      | some start, endOpt => some (start.byteIdx, endOpt.map (·.byteIdx))
      | none, _ => none
    { node, depth, parentIdx := toAbsoluteParent node baseOffset inheritedParent,
      binders := allBinders, lctx := extLctx, sourcePos := nodePos }

  let newOffset := baseOffset + result.nodes.size
  let some children := result.children | return nodes

  let (childNodes, _) ← children.toList.foldlM (init := ([], newOffset))
    fun (acc, offset) child => do
      let childResult ← traverseExpr lctx child.expr child.stx (depth + 1) offset
        (some (child.parentNodeIdx + baseOffset)) (binders ++ child.binders)
      return (acc ++ childResult, offset + childResult.length)

  return nodes ++ childNodes

structure PrettyPrintedNode where
  kind : NodeKind
  content : String
  position : Option Nat  -- byte offset, assigned later
  endPosition : Option Nat  -- end byte offset
  parentIdx : Option Nat
  edgeStrength : Nat
  expectedType : String
  isComplete : Bool
  bindings : List LocalBinding  -- per-node bindings
  displayExpr : Expr  -- for position matching
  deriving Inhabited

def ppTraversedNode (term : CollectedTerm) (baseLctx : LocalContext) (t : TraversedNode)
    (nav : SearchExpression.NavigationContext) : IO PrettyPrintedNode := do
  let (content, expectedType, nodeBindings) ← term.ctx.runMetaM baseLctx do
    let (extLctx, fvars) ← extendContext baseLctx t.binders
    let substExpr := if t.binders.isEmpty then t.node.expr else t.node.expr.instantiate fvars.reverse
    -- Extract pattern from original syntax if available
    let armPattern? : Option String := t.node.patternSyntax.bind fun stx =>
      match stx.getSubstring? (withLeading := false) (withTrailing := false) with
      | some ss => some ss.toString.trimAscii.toString
      | none => none
    let (exprToPrint, bindingsLctx) ← match t.node.kind with
      | .branch _ =>
        if substExpr.isLambda then
          Meta.withLCtx extLctx {} do
            lambdaTelescope substExpr fun _ body => return (body, ← getLCtx)
        else
          pure (substExpr, extLctx)
      | _ => pure (substExpr, extLctx)
    let printLctx := bindingsLctx.sanitizeNames.run' { options := {} }
    let content ← match armPattern? with
      | some pattern => pure pattern
      | none => ppExprStr (term.ctx.toPPContext printLctx) exprToPrint
    -- Use expectedType from TermInfo when available; skip inference when none
    let expectedType ← match term.termInfo.expectedType? with
      | some ty => forallBoundedTelescope ty (some 1) fun _ body => do
          let lctx := (← getLCtx).sanitizeNames.run' { options := {} }
          ppExprStr (term.ctx.toPPContext lctx) body
      | none => pure ""
    -- Format bindings for this node's local context (includes lambda-bound vars for branches)
    let bindings ← formatBindings (term.ctx.toPPContext printLctx) printLctx nav
    return (content, expectedType, bindings)

  return { kind := t.node.kind, content,
           position := t.sourcePos.map Prod.fst,
           endPosition := t.sourcePos.bind Prod.snd,
           parentIdx := t.parentIdx,
           edgeStrength := t.node.edgeStrength, expectedType, isComplete := isCompleteExpr t.node.expr,
           bindings := nodeBindings, displayExpr := t.node.expr }

def buildChildrenMap (nodes : Array PrettyPrintedNode) : Std.HashMap Nat (Array (Nat × Nat)) :=
  nodes.zipIdx.foldl (init := {}) fun map (node, idx) =>
    match node.parentIdx with
    | some pid => map.insert pid ((map.get? pid |>.getD #[]).push (idx, node.edgeStrength))
    | none => map

def toGraphNode (nodes : Array PrettyPrintedNode) (childrenMap : Std.HashMap Nat (Array (Nat × Nat)))
    (diagnostics : DiagnosticsArray) (text : FileMap) (idx : Nat) (node : PrettyPrintedNode) : GraphNode :=
  -- Get parent's bindings for diff computation
  let parentBindings : List LocalBinding := node.parentIdx.bind (fun pid => nodes[pid]?) |>.map (·.bindings) |>.getD []
  -- Compute diffed bindings
  let diffedBindings := diffBindingsByKey parentBindings node.bindings
  let edges := (childrenMap.get? idx |>.getD #[]).map fun (cid, strength) =>
    { target := cid, label := nodes[cid]?.map (·.kind.branchLabel) |>.join,
      kind := none, strength := some strength, attributes := Json.mkObj [] : GraphEdge }
  -- Convert byte offset to LSP position
  let lspPos := node.position.map (fun off => text.utf8PosToLspPos ⟨off⟩) |>.getD ⟨0, 0⟩
  let lspEndPos := node.endPosition.map (fun off => text.utf8PosToLspPos ⟨off⟩)
  -- Extract diagnostics for this node's source range
  let nodeRange : SourceRange := match node.position, node.endPosition with
    | some start, some stop => { start := text.utf8PosToLspPos ⟨start⟩, stop := text.utf8PosToLspPos ⟨stop⟩ }
    | some start, none => let pos := text.utf8PosToLspPos ⟨start⟩; { start := pos, stop := pos }
    | _, _ => { start := lspPos, stop := lspPos }
  let nodeDiagnostics := extractDiagnosticsForRange diagnostics nodeRange
  { id := idx, content := .plain node.content, kind := s!"{node.kind}", position := lspPos,
    endPosition := lspEndPos,
    edges, parent := node.parentIdx, depth := node.parentIdx.map (· + 1) |>.getD 0,
    metadata := Json.mkObj [
      ("bindings", toJson diffedBindings),
      ("expected_type", node.expectedType), ("is_complete", node.isComplete),
      ("branch_label", node.kind.branchLabel.getD "") ],
    diagnostics := nodeDiagnostics }

def extractInitialContext (bindings : List LocalBinding) : Array LocalBinding :=
  (bindings.filter fun b =>
    b.bindingKind == .funParam && b.name.isDisplayableName).toArray

def computeFunctionalDagPure (infoTree : InfoTree) (position : Lsp.Position)
    (ctx : DagContext) (diagnostics : DiagnosticsArray := #[]) : IO (Option GenericDag) := do

  let (terms, _, binderCache) := collectTermsPositionsAndBinders infoTree ctx.fileMap
  let rules ← registry.getRules
  let some term := findOutermostTerm terms ctx.fileMap position (LeanPrism.anyRuleApplies rules ·)
    | return none

  let lctx := term.termInfo.lctx.sanitizeNames.run' {options := {}}
  let nav : SearchExpression.NavigationContext := { binderCache, fileUri := ctx.fileUri }

  let traversalResult ← term.ctx.runMetaM lctx
    (traverseExpr lctx term.termInfo.expr (some term.termInfo.stx) 0 0 none #[])
  if traversalResult.isEmpty then return none

  let ppNodes ← traversalResult.toArray.mapM (ppTraversedNode term lctx · nav)
  let childrenMap := buildChildrenMap ppNodes
  let graphNodes := ppNodes.mapIdx (toGraphNode ppNodes childrenMap diagnostics ctx.fileMap)

  -- Extract initial bindings from root node
  let initialBindings := ppNodes[0]?.map (·.bindings) |>.getD []

  return some {
    displayStyle := .dataflow, nodes := graphNodes, metadata := Json.mkObj [],
    rootNodeId := if graphNodes.isEmpty then none else some 0,
    currentNodeId := findCurrentNodeId graphNodes ctx.fileMap position,
    blockInput := extractInitialContext initialBindings,
    blockName := getBlockNameFromContext term.ctx,
    blockKind := getBlockKind infoTree,
    blockOutput := ppNodes[0]?.map (·.expectedType) |>.map .plain,
    orphans := #[]
  }

end LeanPrism.DataFlow
