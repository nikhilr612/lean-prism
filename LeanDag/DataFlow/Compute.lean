import Lean
import Lean.Meta.Basic
import LeanDag.Protocol
import LeanDag.Graph
import LeanDag.SearchExpression
import LeanDag.Logging
import LeanDag.DataFlow.Types

/-!
# Functional DAG Computation

Main entry point for computing functional DAGs from term-mode Lean code.
Uses the rule-based decomposition system from `LeanDag.DataFlow.Types`.
-/

open Lean Elab Server Meta
open LeanDag (getDefinitionName)
open LeanDag.SearchExpression (CollectedTerm DagContext collectTerms collectTermsAndBinders findOutermostTerm findCurrentNodeId buildBinderCache ppExprStr)
open LeanDag.DataFlow

namespace LeanDag.DataFlow

/-! # Type Pretty-Printing -/

/-- Pretty-print a type, extracting the return type for function types. -/
def ppGoalType (ctx : ContextInfo) (ty : Expr) : MetaM String :=
  forallBoundedTelescope ty (some 1) fun _ body => do
    ppExprStr (ctx.toPPContext (← getLCtx)) body

/-! # Expression Traversal -/

private def maxTraverseDepth : Nat := 20

/-- Result of traversing an expression: (node, depth, absolute parent index, enclosing binders). -/
abbrev TraversalResult := List (RuleNode × Nat × Option Nat × Array EnclosingBinder)

/-- Recursively traverse an expression using rule-based decomposition.
    Returns a list of (RuleNode, depth, absoluteParentIndex, enclosingBinders) tuples.
    The baseOffset is used to convert relative parentIndex to absolute.
    The inheritedParent is used to connect the root node of this traversal to its parent.
    The enclosingBinders are lambda parameters from outer scopes needed for pretty-printing. -/
partial def traverseExpr (lctx : LocalContext) (e : Expr) (depth : Nat) (baseOffset : Nat)
    (inheritedParent : Option Nat := none) (enclosingBinders : Array EnclosingBinder := #[])
    : MetaM TraversalResult := do
  if depth >= maxTraverseDepth then return []

  match ← registry.findRule e with
  | some rule =>
    match ← rule.run e lctx with
    | some result =>
      -- Convert relative parentIndex to absolute for each node
      -- Root nodes (parentIndex = none) inherit the parent from the caller
      let nodesWithAbsParent := result.nodes.toList.mapIdx fun _ node =>
        let absParentIdx := match node.parentIndex with
          | some idx => some (idx + baseOffset)
          | none => inheritedParent
        (node, depth, absParentIdx, enclosingBinders)

      -- New offset for children includes all nodes from this decomposition
      let newOffset := baseOffset + result.nodes.size

      -- Recursively traverse children, each child's root connects to its specified parent
      -- Each child may add more enclosing binders from lambdas it unwraps
      let childResults ← match result.children with
        | some children =>
          children.toList.foldlM (init := ([], newOffset)) fun (acc, offset) (child, parentIdx, childBinders) => do
            let absParentIdx := parentIdx + baseOffset
            let allBinders := enclosingBinders ++ childBinders
            let childNodes ← traverseExpr lctx child (depth + 1) offset (some absParentIdx) allBinders
            let nextOffset := offset + childNodes.length
            return (acc ++ childNodes, nextOffset)
        | none => pure ([], newOffset)

      return nodesWithAbsParent ++ childResults.1
    | none => return []
  | none => return []

/-! # DAG Construction -/

/-- Pretty-print a RuleNode using its enclosing binders for proper scoping. -/
def ppRuleNode (term : CollectedTerm) (lctx : LocalContext) (node : RuleNode)
    (enclosingBinders : Array EnclosingBinder) : MetaM (String × String) := do
  let (extendedLctx, fvars) ← enclosingBinders.foldlM (init := (lctx, #[])) fun (ctx, fvs) binder => do
    let fvarId ← mkFreshFVarId
    let newCtx := ctx.mkLocalDecl fvarId binder.name binder.type
    return (newCtx, fvs.push (.fvar fvarId))
  let substExpr := if enclosingBinders.isEmpty then node.expr
    else node.expr.instantiate (fvars.reverse)
  let extendedPpCtx := term.ctx.toPPContext extendedLctx
  let exprStr ← ppExprStr extendedPpCtx substExpr
  let typeStr ← match term.termInfo.expectedType? with
    | some ty => ppGoalType term.ctx ty
    | none => ppGoalType term.ctx (← Meta.inferType substExpr)
  return (exprStr, typeStr)

/-- Build GraphNodes directly from traversal results. -/
def buildGraphNodes (term : CollectedTerm) (lctx : LocalContext)
    (traversalResult : TraversalResult) (exprPosMap : Std.HashMap UInt64 String.Pos.Raw)
    (baseLspPos : Lsp.Position) (bindings : List ParsedBinding) (text : FileMap)
    : IO (Array GraphNode) := do
  let nodeData ← traversalResult.toArray.mapIdxM fun idx (node, depth, absParentIdx, enclosingBinders) => do
    let lspPos : Lsp.Position := match exprPosMap.get? node.expr.hash with
      | some pos => text.utf8PosToLspPos pos
      | none => ⟨baseLspPos.line + depth, baseLspPos.character⟩
    let (exprStr, typeStr) ← term.ctx.runMetaM lctx do
      ppRuleNode term lctx node enclosingBinders
    return (node.kind, exprStr, lspPos, absParentIdx, node.edgeStrength, typeStr, isCompleteExpr node.expr)

  -- Build parent→children map
  let mut childrenMap : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for h : i in [:nodeData.size] do
    let (_, _, _, absParentIdx, edgeStrength, _, _) := nodeData[i]
    if let some parentIdx := absParentIdx then
      let entry := (i, edgeStrength)
      childrenMap := childrenMap.insert parentIdx
        ((childrenMap.get? parentIdx |>.getD #[]).push entry)

  -- Build GraphNodes
  return nodeData.mapIdx fun idx (kind, exprStr, lspPos, absParentIdx, _, typeStr, isComplete) =>
    let parentBindings := absParentIdx.bind (fun _ => some bindings) |>.getD []
    let depth := absParentIdx.map (· + 1) |>.getD 0
    let childrenWithStrength := childrenMap.get? idx |>.getD #[]
    let edges := childrenWithStrength.map fun (cid, strength) =>
      { target := cid
        label := nodeData[cid]?.map (·.1.branchLabel) |>.join
        kind := none
        strength := some strength
        attributes := Json.mkObj [] : GraphEdge }
    { id := idx
      content := .plain exprStr
      kind := s!"{kind}"
      position := lspPos
      edges, parent := absParentIdx, depth
      metadata := Json.mkObj [
        ("bindings_before", bindingsToJson (parentBindings.map (·.binding)).toArray),
        ("bindings_after", bindingsToJson (bindings.map (·.binding)).toArray),
        ("new_binding_indices", Json.arr (newBindingIndices parentBindings bindings |>.map toJson)),
        ("expected_type", typeStr),
        ("is_complete", isComplete),
        ("branch_label", kind.branchLabel.getD "")
      ] }

/-- Extract initial context (function parameters) from bindings. -/
def extractInitialContext (bindings : List ParsedBinding) : Array LocalBinding :=
  bindings.map (·.binding) |>.toArray.filter fun b =>
    b.bindingKind == .funParam && !b.name.any (· == '✝') && b.name.isUserVisible

/-! # Main Entry Point -/

/-- Parse term-mode InfoTree and build GenericDag with dataflow display style. -/
def computeFunctionalDagPure (infoTree : InfoTree) (position : Lsp.Position)
    (ctx : DagContext) : IO (Option GenericDag) := do
  log! s!"computeFunctionalDagPure: position={position}"

  let isTermMode := isTermModeTree infoTree
  log! s!"  isTermModeTree={isTermMode}"
  unless isTermMode do return none

  let (terms, binderCache) := collectTermsAndBinders infoTree ctx.fileMap
  let rules ← registry.getRules

  let some term := findOutermostTerm terms ctx.fileMap position (LeanDag.anyRuleApplies rules ·)
    | do
      log! s!"  No outermost term found matching rules"
      return none

  let lctx := term.termInfo.lctx.sanitizeNames.run' {options := {}}
  let ppCtx := term.ctx.toPPContext lctx
  let nav : SearchExpression.NavigationContext := { binderCache, fileUri := ctx.fileUri }
  let bindings ← formatBindings ppCtx lctx nav
  let baseLspPos : Lsp.Position := match term.startPos with
    | some pos => ctx.fileMap.utf8PosToLspPos pos
    | none => ⟨0, 0⟩

  let exprPosMap : Std.HashMap UInt64 String.Pos.Raw := terms.foldl (init := {}) fun map t =>
    match t.startPos with
    | some pos => map.insert t.termInfo.expr.hash pos
    | none => map

  let traversalResult ← term.ctx.runMetaM lctx do
    traverseExpr lctx term.termInfo.expr 0 0

  if traversalResult.isEmpty then
    log! s!"  returning none (no traversal results)"
    return none

  let graphNodes ← buildGraphNodes term lctx traversalResult exprPosMap baseLspPos bindings ctx.fileMap
  log! s!"  built {graphNodes.size} nodes"

  let definitionName := getDefinitionName infoTree
  let expectedType := graphNodes[0]?.bind (·.metadata.getObjValAs? String "expected_type" |>.toOption)

  return some {
    displayStyle := .dataflow
    nodes := graphNodes
    rootNodeId := if graphNodes.isEmpty then none else some 0
    currentNodeId := findCurrentNodeId graphNodes position
    initialContext := extractInitialContext bindings
    definitionName
    definitionType := expectedType.map .plain
    orphans := #[]
    metadata := Json.mkObj []
  }

end LeanDag.DataFlow
