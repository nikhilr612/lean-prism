import Lean
import Lean.Meta.Basic
import LeanPrism.Protocol
import LeanPrism.Graph
import LeanPrism.GraphError
import LeanPrism.SearchExpression
import LeanPrism.Logging
import LeanPrism.NameUtils
import LeanPrism.DataFlow.Types
import LeanPrism.SemanticTableau.Builder

open Lean Elab Server Meta
open LeanPrism (getBlockNameFromContext getBlockKind GraphError)
open LeanPrism.SearchExpression (CollectedTerm DagContext BinderCache collectTermsPositionsAndBinders findOutermostTerm findCurrentNodeId ppExprStr)
open LeanPrism.DataFlow
open LeanPrism.SemanticTableau (DiagnosticsArray extractDiagnosticsForRange)
open LeanPrism.DiffText (diffBindingsByKey)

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
    (nav : SearchExpression.NavigationContext) : MetaM PrettyPrintedNode := do
  let (extLctx, fvars) ← extendContext baseLctx t.binders
  let substExpr := if t.binders.isEmpty then t.node.expr else t.node.expr.instantiate fvars.reverse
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
  let expectedType ← match term.termInfo.expectedType? with
    | some ty => forallBoundedTelescope ty (some 1) fun _ body => do
        let lctx := (← getLCtx).sanitizeNames.run' { options := {} }
        ppExprStr (term.ctx.toPPContext lctx) body
    | none => pure ""
  let bindings ← formatBindings (term.ctx.toPPContext printLctx) printLctx nav

  return { kind := t.node.kind, content,
           position := t.sourcePos.map Prod.fst,
           endPosition := t.sourcePos.bind Prod.snd,
           parentIdx := t.parentIdx,
           edgeStrength := t.node.edgeStrength, expectedType, isComplete := isCompleteExpr t.node.expr,
           bindings, displayExpr := t.node.expr }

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
  let diffedBindings := diffBindingsByKey parentBindings.toArray node.bindings.toArray
  let edges := (childrenMap.get? idx |>.getD #[]).map fun (cid, strength) =>
    { target := cid, label := nodes[cid]?.map (·.kind.branchLabel) |>.join,
      kind := none, strength := some strength, attributes := Json.mkObj [] : GraphEdge }
  -- Convert byte offset to LSP position
  let lspPos := node.position.map (fun off => text.utf8PosToLspPos ⟨off⟩) |>.getD ⟨0, 0⟩
  let lspEndPos := node.endPosition.map (fun off => text.utf8PosToLspPos ⟨off⟩)
  let nodeRange : Lsp.Range := match node.position, node.endPosition with
    | some start, some stop => { start := text.utf8PosToLspPos ⟨start⟩, «end» := text.utf8PosToLspPos ⟨stop⟩ }
    | some start, none => let pos := text.utf8PosToLspPos ⟨start⟩; { start := pos, «end» := pos }
    | _, _ => { start := lspPos, «end» := lspPos }
  let nodeDiagnostics := extractDiagnosticsForRange diagnostics nodeRange
  let hasError := nodeDiagnostics.any fun d => d.severity == .error
  let isComplete := node.isComplete && !hasError
  { id := idx, content := .plain node.content, kind := s!"{node.kind}", position := lspPos,
    endPosition := lspEndPos,
    edges, parent := node.parentIdx, depth := node.parentIdx.map (· + 1) |>.getD 0,
    metadata := Json.mkObj [
      ("bindings", toJson diffedBindings),
      ("expected_type", node.expectedType), ("is_complete", isComplete),
      ("branch_label", node.kind.branchLabel.getD "") ],
    diagnostics := nodeDiagnostics }

def extractInitialContext (bindings : List LocalBinding) : Array LocalBinding :=
  (bindings.filter fun b =>
    b.bindingKind == .funParam && b.name.isDisplayableName).toArray

def computeFunctionalDagPure (infoTree : InfoTree) (position : Lsp.Position)
    (ctx : DagContext) (diagnostics : DiagnosticsArray := #[]) : MetaM (Except GraphError GenericDag) := do

  let (terms, _, binderCache) := collectTermsPositionsAndBinders infoTree ctx.fileMap
  let rules ← registry.getRules
  match findOutermostTerm terms ctx.fileMap position (LeanPrism.anyRuleApplies rules ·) with
  | .error e => return .error e
  | .ok term =>

  let lctx := term.termInfo.lctx.sanitizeNames.run' {options := {}}
  let nav : SearchExpression.NavigationContext := { binderCache, fileUri := ctx.fileUri }

  let traversalResult ← traverseExpr lctx term.termInfo.expr (some term.termInfo.stx) 0 0 none #[]
  if traversalResult.isEmpty then return Except.error (.emptyTraversal position)

  let ppNodes ← traversalResult.toArray.mapM (ppTraversedNode term lctx · nav)
  let childrenMap := buildChildrenMap ppNodes
  let graphNodes := ppNodes.mapIdx (toGraphNode ppNodes childrenMap diagnostics ctx.fileMap)

  let initialBindings := ppNodes[0]?.map (·.bindings) |>.getD []

  return Except.ok {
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
