import Lean
import Lean.Meta.Basic
import LeanPrism.Protocol
import LeanPrism.Graph
import LeanPrism.SearchExpression
import LeanPrism.Logging
import LeanPrism.DataFlow.Types
import LeanPrism.SemanticTableau.Builder

open Lean Elab Server Meta
open LeanPrism (getBlockName getBlockKind)
open LeanPrism.SearchExpression (CollectedTerm DagContext collectTermsAndBinders findOutermostTerm findCurrentNodeId ppExprStr)
open LeanPrism.DataFlow
open LeanPrism.SemanticTableau (DiagnosticsArray extractDiagnosticsForRange)
open LeanPrism.SemanticTableau.InfoTreeParser (SourceRange)

namespace LeanPrism.DataFlow

private def maxTraverseDepth : Nat := 20

structure TraversedNode where
  node : RuleNode
  depth : Nat
  parentIdx : Option Nat
  binders : Array EnclosingBinder

abbrev TraversalResult := List TraversedNode

private def toAbsoluteParent (node : RuleNode) (baseOffset : Nat) (inheritedParent : Option Nat) : Option Nat :=
  node.parentIndex.map (· + baseOffset) |>.orElse fun _ => inheritedParent

partial def traverseExpr (lctx : LocalContext) (e : Expr) (depth : Nat) (baseOffset : Nat)
    (inheritedParent : Option Nat := none) (binders : Array EnclosingBinder := #[])
    : MetaM TraversalResult := do
  if depth >= maxTraverseDepth then return []
  let some rule ← registry.findRule e | return []
  let some result ← rule.run e lctx | return []

  let nodes := result.nodes.toList.map fun node =>
    { node, depth, parentIdx := toAbsoluteParent node baseOffset inheritedParent, binders }

  let newOffset := baseOffset + result.nodes.size
  let some children := result.children | return nodes

  let (childNodes, _) ← children.toList.foldlM (init := ([], newOffset))
    fun (acc, offset) (child, parentIdx, childBinders) => do
      let childResult ← traverseExpr lctx child (depth + 1) offset
        (some (parentIdx + baseOffset)) (binders ++ childBinders)
      return (acc ++ childResult, offset + childResult.length)

  return nodes ++ childNodes

structure PrettyPrintedNode where
  kind : NodeKind
  content : String
  position : Lsp.Position
  parentIdx : Option Nat
  edgeStrength : Nat
  expectedType : String
  isComplete : Bool

def extendContext (lctx : LocalContext) (binders : Array EnclosingBinder)
    : MetaM (LocalContext × Array Expr) :=
  binders.foldlM (init := (lctx, #[])) fun (ctx, fvs) binder => do
    let fvarId ← mkFreshFVarId
    return (ctx.mkLocalDecl fvarId binder.name binder.type, fvs.push (.fvar fvarId))

def ppTraversedNode (term : CollectedTerm) (lctx : LocalContext) (t : TraversedNode)
    (exprPosMap : Std.HashMap UInt64 String.Pos.Raw) (baseLspPos : Lsp.Position) (text : FileMap)
    : IO PrettyPrintedNode := do
  let position := exprPosMap.get? t.node.expr.hash
    |>.map text.utf8PosToLspPos
    |>.getD ⟨baseLspPos.line + t.depth, baseLspPos.character⟩

  let (content, expectedType) ← term.ctx.runMetaM lctx do
    let (extLctx, fvars) ← extendContext lctx t.binders
    let substExpr := if t.binders.isEmpty then t.node.expr else t.node.expr.instantiate fvars.reverse
    let content ← ppExprStr (term.ctx.toPPContext extLctx) substExpr
    let expectedType ← match term.termInfo.expectedType? with
      | some ty => forallBoundedTelescope ty (some 1) fun _ body => do
          ppExprStr (term.ctx.toPPContext (← getLCtx)) body
      | none => forallBoundedTelescope (← Meta.inferType substExpr) (some 1) fun _ body => do
          ppExprStr (term.ctx.toPPContext (← getLCtx)) body
    return (content, expectedType)

  return { kind := t.node.kind, content, position, parentIdx := t.parentIdx,
           edgeStrength := t.node.edgeStrength, expectedType, isComplete := isCompleteExpr t.node.expr }

def buildChildrenMap (nodes : Array PrettyPrintedNode) : Std.HashMap Nat (Array (Nat × Nat)) :=
  nodes.zipIdx.foldl (init := {}) fun map (node, idx) =>
    match node.parentIdx with
    | some pid => map.insert pid ((map.get? pid |>.getD #[]).push (idx, node.edgeStrength))
    | none => map

def toGraphNode (nodes : Array PrettyPrintedNode) (childrenMap : Std.HashMap Nat (Array (Nat × Nat)))
    (bindings : List ParsedBinding) (diagnostics : DiagnosticsArray) (idx : Nat) (node : PrettyPrintedNode) : GraphNode :=
  let parentBindings := node.parentIdx.map (fun _ => bindings) |>.getD []
  let edges := (childrenMap.get? idx |>.getD #[]).map fun (cid, strength) =>
    { target := cid, label := nodes[cid]?.map (·.kind.branchLabel) |>.join,
      kind := none, strength := some strength, attributes := Json.mkObj [] : GraphEdge }
  -- Extract diagnostics for this node's position (use single line as source range)
  let nodeRange : SourceRange := { start := node.position, stop := node.position }
  let nodeDiagnostics := extractDiagnosticsForRange diagnostics nodeRange
  { id := idx, content := .plain node.content, kind := s!"{node.kind}", position := node.position,
    edges, parent := node.parentIdx, depth := node.parentIdx.map (· + 1) |>.getD 0,
    metadata := Json.mkObj [
      ("bindings_before", bindingsToJson (parentBindings.map (·.binding)).toArray),
      ("bindings_after", bindingsToJson (bindings.map (·.binding)).toArray),
      ("new_binding_indices", Json.arr (newBindingIndices parentBindings bindings |>.map toJson)),
      ("expected_type", node.expectedType), ("is_complete", node.isComplete),
      ("branch_label", node.kind.branchLabel.getD "") ],
    diagnostics := nodeDiagnostics }

def extractInitialContext (bindings : List ParsedBinding) : Array LocalBinding :=
  (bindings.filterMap fun b =>
    if b.binding.bindingKind == .funParam && !b.binding.name.any (· == '✝') && b.binding.name.isUserVisible
    then some b.binding else none).toArray

def computeFunctionalDagPure (infoTree : InfoTree) (position : Lsp.Position)
    (ctx : DagContext) (diagnostics : DiagnosticsArray := #[]) : IO (Option GenericDag) := do
  unless isTermModeTree infoTree do return none

  let (terms, binderCache) := collectTermsAndBinders infoTree ctx.fileMap
  let rules ← registry.getRules
  let some term := findOutermostTerm terms ctx.fileMap position (LeanPrism.anyRuleApplies rules ·)
    | return none

  let lctx := term.termInfo.lctx.sanitizeNames.run' {options := {}}
  let bindings ← formatBindings (term.ctx.toPPContext lctx) lctx { binderCache, fileUri := ctx.fileUri }
  let baseLspPos := term.startPos.map ctx.fileMap.utf8PosToLspPos |>.getD ⟨0, 0⟩
  let exprPosMap := terms.foldl (init := ({} : Std.HashMap UInt64 String.Pos.Raw)) fun map t =>
    t.startPos.map (map.insert t.termInfo.expr.hash ·) |>.getD map

  let traversalResult ← term.ctx.runMetaM lctx (traverseExpr lctx term.termInfo.expr 0 0)
  if traversalResult.isEmpty then return none

  let ppNodes ← traversalResult.toArray.mapM (ppTraversedNode term lctx · exprPosMap baseLspPos ctx.fileMap)
  let childrenMap := buildChildrenMap ppNodes
  let graphNodes := ppNodes.mapIdx (toGraphNode ppNodes childrenMap bindings diagnostics)

  return some {
    displayStyle := .dataflow, nodes := graphNodes, metadata := Json.mkObj [],
    rootNodeId := if graphNodes.isEmpty then none else some 0,
    currentNodeId := findCurrentNodeId graphNodes position,
    blockInput := extractInitialContext bindings,
    blockName := getBlockName infoTree,
    blockKind := getBlockKind infoTree,
    blockOutput := ppNodes[0]?.map (·.expectedType) |>.map .plain,
    orphans := #[]
  }

end LeanPrism.DataFlow
