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

/-! # Processed Node -/

/-- A node after pretty-printing, ready for deduplication and graph building. -/
structure ProcessedNode where
  kind : NodeKind
  expression : String
  position : Lsp.Position
  absParentIdx : Option Nat
  edgeStrength : Nat
  bindings : List ParsedBinding
  expectedType : Option String
  isComplete : Bool
  origIdx : Nat
  deriving Inhabited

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

/-- Process traversal results into ProcessedNodes with pretty-printing. -/
def processTraversalResults (term : CollectedTerm) (lctx : LocalContext)
    (traversalResult : TraversalResult) (exprPosMap : Std.HashMap UInt64 String.Pos.Raw)
    (baseLspPos : Lsp.Position) (bindings : List ParsedBinding) (text : FileMap)
    : IO (Array ProcessedNode) := do
  let mut result : Array ProcessedNode := #[]
  let mut origIdx : Nat := 0
  for (node, depth, absParentIdx, enclosingBinders) in traversalResult do
    let lspPos : Lsp.Position := match exprPosMap.get? node.expr.hash with
      | some pos => text.utf8PosToLspPos pos
      | none => ⟨baseLspPos.line + depth, baseLspPos.character⟩
    let (exprStr, typeStr) ← term.ctx.runMetaM lctx do
      ppRuleNode term lctx node enclosingBinders
    result := result.push {
      kind := node.kind
      expression := exprStr
      position := lspPos
      absParentIdx
      edgeStrength := node.edgeStrength
      bindings
      expectedType := some typeStr
      isComplete := isCompleteExpr node.expr
      origIdx
    }
    origIdx := origIdx + 1
  return result

/-- Sort nodes by position (line, then character). -/
def sortByPosition (nodes : Array ProcessedNode) : Array ProcessedNode :=
  nodes.insertionSort fun a b =>
    a.position.line < b.position.line ||
    (a.position.line == b.position.line && a.position.character < b.position.character)

/-- Deduplicate nodes by (position, expression), returning mapping from old to new indices. -/
def deduplicateNodes (nodes : Array ProcessedNode)
    : Array ProcessedNode × Std.HashMap Nat Nat := Id.run do
  let mut seen : Std.HashMap (Nat × Nat × String) Nat := {}
  let mut result : Array ProcessedNode := #[]
  let mut origToNew : Std.HashMap Nat Nat := {}
  for node in nodes do
    let key := (node.position.line, node.position.character, node.expression)
    match seen.get? key with
    | some existingIdx =>
      origToNew := origToNew.insert node.origIdx existingIdx
    | none =>
      let newIdx := result.size
      seen := seen.insert key newIdx
      origToNew := origToNew.insert node.origIdx newIdx
      result := result.push node
  (result, origToNew)

/-- Build GraphNodes directly from ProcessedNodes. -/
def buildGraphNodes (nodes : Array ProcessedNode) (origToNew : Std.HashMap Nat Nat)
    : Array GraphNode := Id.run do
  -- Build parent→children map with edge strengths
  let mut childrenMap : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for h : i in [:nodes.size] do
    let node := nodes[i]
    if let some parentOrigIdx := node.absParentIdx then
      if let some parentNewIdx := origToNew.get? parentOrigIdx then
        let entry := (i, node.edgeStrength)
        childrenMap := childrenMap.insert parentNewIdx
          ((childrenMap.get? parentNewIdx |>.getD #[]).push entry)

  -- Build GraphNodes
  nodes.mapIdx fun idx node =>
    let parentId := node.absParentIdx.bind origToNew.get?
    let parentBindings := parentId.bind (nodes[·]?) |>.map (·.bindings) |>.getD []
    let depth := parentId.map (· + 1) |>.getD 0
    let childrenWithStrength := childrenMap.get? idx |>.getD #[]
    let edges := childrenWithStrength.map fun (cid, strength) =>
      { target := cid
        label := nodes[cid]?.map (·.kind.branchLabel) |>.join
        kind := none
        strength := some strength
        attributes := Json.mkObj [] : GraphEdge }
    { id := idx
      content := .plain node.expression
      kind := s!"{node.kind}"
      position := node.position
      edges, parent := parentId, depth
      metadata := Json.mkObj [
        ("bindings_before", bindingsToJson (parentBindings.map (·.binding)).toArray),
        ("bindings_after", bindingsToJson (node.bindings.map (·.binding)).toArray),
        ("new_binding_indices", Json.arr (newBindingIndices parentBindings node.bindings |>.map toJson)),
        ("expected_type", node.expectedType.getD ""),
        ("is_complete", node.isComplete),
        ("branch_label", node.kind.branchLabel.getD "")
      ] }

/-- Extract initial context (function parameters) from first node. -/
def extractInitialContext (nodes : Array ProcessedNode) : Array LocalBinding :=
  nodes[0]?.map (·.bindings.map (·.binding) |>.toArray.filter fun b =>
    b.bindingKind == .funParam && !b.name.any (· == '✝') && b.name.isUserVisible
  ) |>.getD #[]

/-- Build GenericDag from ProcessedNodes. -/
def buildDag (nodes : Array ProcessedNode) (position : Lsp.Position) (definitionName : Option String)
    : GenericDag :=
  if nodes.isEmpty then
    { displayStyle := .dataflow, nodes := #[], metadata := Json.mkObj [] }
  else Id.run do
    let sorted := sortByPosition nodes
    let (deduped, origToNew) := deduplicateNodes sorted
    let graphNodes := buildGraphNodes deduped origToNew
    return {
      displayStyle := .dataflow
      nodes := graphNodes
      rootNodeId := if graphNodes.isEmpty then none else some 0
      currentNodeId := findCurrentNodeId graphNodes position
      initialContext := extractInitialContext deduped
      definitionName
      definitionType := deduped[0]?.bind (·.expectedType) |>.map .plain
      orphans := #[]
      metadata := Json.mkObj []
    }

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

  let processedNodes ← processTraversalResults term lctx traversalResult exprPosMap baseLspPos bindings ctx.fileMap
  log! s!"  processed {processedNodes.size} nodes"

  let definitionName := getDefinitionName infoTree
  let dag := buildDag processedNodes position definitionName
  log! s!"  buildDag returned {dag.nodes.size} nodes, initialContext={dag.initialContext.size}"

  return some dag

end LeanDag.DataFlow
