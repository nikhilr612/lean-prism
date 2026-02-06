import Lean
import Lean.Meta.Basic
import LeanDag.Protocol
import LeanDag.Graph
import LeanDag.SearchExpression
import LeanDag.Logging
import LeanDag.DataFlow.Types
import LeanDag.DataFlow.RuleRegistry

/-!
# Functional DAG Computation

Main entry point for computing functional DAGs from term-mode Lean code.
Uses the rule-based decomposition system from `LeanDag.DataFlow.RuleRegistry`.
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
abbrev TraversalResult := List (ProtoNode × Nat × Option Nat × Array EnclosingBinder)

/-- Recursively traverse an expression using rule-based decomposition.
    Returns a list of (ProtoNode, depth, absoluteParentIndex, enclosingBinders) tuples.
    The baseOffset is used to convert relative parentIndex to absolute.
    The inheritedParent is used to connect the root node of this traversal to its parent.
    The enclosingBinders are lambda parameters from outer scopes needed for pretty-printing. -/
partial def traverseExpr (lctx : LocalContext) (e : Expr) (depth : Nat) (baseOffset : Nat)
    (inheritedParent : Option Nat := none) (enclosingBinders : Array EnclosingBinder := #[])
    : MetaM TraversalResult := do
  if depth >= maxTraverseDepth then return []

  match ← findRule e with
  | some rule =>
    match ← rule.decompose e lctx with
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

/-! # Term Info Collection -/

/-- Collect term steps by traversing expressions using rule-based decomposition. Pure version. -/
def collectTermInfosPure (pctx : TermParserContext) (terms : Array CollectedTerm)
    : IO (List ParsedTermStep) := do
  let rules ← getRules

  log! s!"  [collectTermInfosPure] rules.size={rules.size}, terms.size={terms.size}"

  -- Filter terms that match rules (for debugging)
  let matchingTerms := terms.filter fun t => anyRuleApplies rules t.termInfo.expr
  log! s!"  [collectTermInfosPure] rules.size={rules.size}, matchingTerms.size={matchingTerms.size}"

  -- Find outermost matching expression using shared utility
  let some term := findOutermostTerm terms pctx.text pctx.position (anyRuleApplies rules ·)
    | do
      log! s!"  [collectTermInfosPure] No outermost term found matching rules"
      return []

  let lctx := term.termInfo.lctx.sanitizeNames.run' {options := {}}
  let ppCtx := term.ctx.toPPContext lctx
  let bindings ← formatBindings ppCtx lctx pctx.toNavigationContext
  let baseLspPos : Lsp.Position := match term.startPos with
    | some pos => pctx.text.utf8PosToLspPos pos
    | none => ⟨0, 0⟩

  -- Build expression position map from all collected terms
  let exprPosMap : Std.HashMap UInt64 String.Pos.Raw := terms.foldl (init := {}) fun map t =>
    match t.startPos with
    | some pos => map.insert t.termInfo.expr.hash pos
    | none => map

  -- Traverse the expression tree using rules
  let traversalResult ← term.ctx.runMetaM lctx do
    traverseExpr lctx term.termInfo.expr 0 0

  -- Convert ProtoNodes to ParsedTermSteps
  let toStep := fun (node : ProtoNode) (depth : Nat) (absParentIdx : Option Nat)
      (enclosingBinders : Array EnclosingBinder) (origIdx : Nat) => do
    -- Try to find real position from expression position map, fall back to depth-based
    let lspPos : Lsp.Position := match exprPosMap.get? node.expr.hash with
      | some pos => pctx.text.utf8PosToLspPos pos
      | none => ⟨baseLspPos.line + depth, baseLspPos.character⟩
    -- Extend local context with enclosing binders and substitute bvars for proper pretty-printing
    let (exprStr, typeStr) ← term.ctx.runMetaM lctx do
      -- Add enclosing binders to local context and collect the fvars
      -- Binders are ordered outer-to-inner, so bvar #0 maps to the last (innermost) binder
      let (extendedLctx, fvars) ← enclosingBinders.foldlM (init := (lctx, #[])) fun (ctx, fvs) binder => do
        let fvarId ← mkFreshFVarId
        let newCtx := ctx.mkLocalDecl fvarId binder.name binder.type
        return (newCtx, fvs.push (.fvar fvarId))
      -- Substitute loose bvars with the corresponding fvars
      -- bvar #0 is the innermost, which corresponds to the last fvar
      let substExpr := if enclosingBinders.isEmpty then node.expr
        else node.expr.instantiate (fvars.reverse)
      let extendedPpCtx := term.ctx.toPPContext extendedLctx
      let exprStr ← ppExprStr extendedPpCtx substExpr
      let typeStr ← match term.termInfo.expectedType? with
        | some ty => ppGoalType term.ctx ty
        | none =>
          -- Use the substituted expression for type inference too
          ppGoalType term.ctx (← Meta.inferType substExpr)
      return (exprStr, typeStr)
    return { expression := exprStr, bindings, expectedType := some typeStr, isBinder := false,
             position := lspPos, depth, nodeKind := node.kind, isComplete := isCompleteExpr node.expr,
             explicitParentIndex := absParentIdx, originalIndex := origIdx : ParsedTermStep }

  let mut result : List ParsedTermStep := []
  let mut origIdx : Nat := 0
  for (node, depth, absParentIdx, enclosingBinders) in traversalResult do
    let step ← toStep node depth absParentIdx enclosingBinders origIdx
    result := step :: result
    origIdx := origIdx + 1

  return result

/-! # DAG Construction -/

/-- Sort steps by position (line, then character). -/
def sortByPosition (steps : List ParsedTermStep) : Array ParsedTermStep :=
  steps.toArray.insertionSort fun a b =>
    a.position.line < b.position.line ||
    (a.position.line == b.position.line && a.position.character < b.position.character)

/-- Deduplicate steps by (position, expression), returning mapping from old to new indices. -/
def deduplicateSteps (steps : Array ParsedTermStep)
    : Array ParsedTermStep × Std.HashMap Nat Nat := Id.run do
  let mut seen : Std.HashMap (Nat × Nat × String) Nat := {}
  let mut result : Array ParsedTermStep := #[]
  let mut origToNew : Std.HashMap Nat Nat := {}

  for step in steps do
    let key := (step.position.line, step.position.character, step.expression)
    match seen.get? key with
    | some existingIdx =>
      -- Duplicate: map this original index to the existing node's new index
      origToNew := origToNew.insert step.originalIndex existingIdx
    | none =>
      let newIdx := result.size
      seen := seen.insert key newIdx
      origToNew := origToNew.insert step.originalIndex newIdx
      result := result.push step

  (result, origToNew)

/-- Build parent relationships for intermediate nodes using explicit parent indices from rules. -/
def buildIntermediateNodes (steps : Array ParsedTermStep) (origToNew : Std.HashMap Nat Nat)
    : Array IntermediateNode :=
  steps.mapIdx fun _ step =>
    -- Look up parent: first find the original parent's new index via the mapping
    let parentId := step.explicitParentIndex.bind origToNew.get?
    let parentBindings := parentId.bind (steps[·]?) |>.map (·.bindings) |>.getD []
    let depth := parentId.map (· + 1) |>.getD 0
    { nodeKind := step.nodeKind, expression := step.expression
      bindings := step.bindings, parentBindings
      expectedType := step.expectedType, position := step.position
      depth, parentId, isComplete := step.isComplete }

/-- Build child map from intermediate nodes. -/
def buildChildrenMap (nodes : Array IntermediateNode) : Std.HashMap Nat (Array Nat) :=
  nodes.zipIdx.foldl (init := {}) fun map (node, idx) =>
    match node.parentId with
    | some pid => map.insert pid ((map.get? pid |>.getD #[]).push idx)
    | none => map

/-- Convert intermediate nodes to GraphNodes. -/
def buildGraphNodes (nodes : Array IntermediateNode) (childrenMap : Std.HashMap Nat (Array Nat))
    : Array GraphNode :=
  nodes.mapIdx fun idx node =>
    let children := childrenMap.get? idx |>.getD #[]
    let edges := children.map fun cid =>
      { target := cid, label := nodes[cid]?.map (·.nodeKind.branchLabel) |>.join
        kind := none, attributes := Json.mkObj [] : GraphEdge }
    { id := idx
      content := .plain node.expression
      kind := s!"{node.nodeKind}"
      position := node.position
      edges, parent := node.parentId, depth := node.depth
      metadata := Json.mkObj [
        ("bindings_before", bindingsToJson (node.parentBindings.map (·.binding)).toArray),
        ("bindings_after", bindingsToJson (node.bindings.map (·.binding)).toArray),
        ("new_binding_indices", Json.arr (newBindingIndices node.parentBindings node.bindings |>.map toJson)),
        ("expected_type", node.expectedType.getD ""),
        ("is_complete", node.isComplete),
        ("branch_label", node.nodeKind.branchLabel.getD "")
      ] }

/-- Extract initial context (function parameters) from first node. -/
def extractInitialContext (nodes : Array IntermediateNode) : Array LocalBinding :=
  nodes[0]?.map (·.bindings.map (·.binding) |>.toArray.filter fun b =>
    b.bindingKind == .funParam && !b.name.any (· == '✝') && b.name.isUserVisible
  ) |>.getD #[]

/-- Build GenericDag from parsed steps. -/
def buildDag (steps : List ParsedTermStep) (position : Lsp.Position) (definitionName : Option String)
    : GenericDag :=
  if steps.isEmpty then
    { displayStyle := .dataflow, nodes := #[], metadata := Json.mkObj [] }
  else Id.run do
    let (dedupedSteps, origToNew) := deduplicateSteps (sortByPosition steps)
    let intermediateNodes := buildIntermediateNodes dedupedSteps origToNew
    let childrenMap := buildChildrenMap intermediateNodes
    let graphNodes := buildGraphNodes intermediateNodes childrenMap

    return {
      displayStyle := .dataflow
      nodes := graphNodes
      rootNodeId := if graphNodes.isEmpty then none else some 0
      currentNodeId := findCurrentNodeId graphNodes position
      initialContext := extractInitialContext intermediateNodes
      definitionName
      definitionType := dedupedSteps[0]?.bind (·.expectedType) |>.map .plain
      orphans := #[]
      metadata := Json.mkObj []
    }

/-! # Main Entry Point -/

/-- Parse term-mode InfoTree and build GenericDag with dataflow display style. Pure version. -/
def computeFunctionalDagPure (infoTree : InfoTree) (position : Lsp.Position)
    (ctx : DagContext) : IO (Option GenericDag) := do
  log! s!"computeFunctionalDagPure: position={position}"

  let isTermMode := isTermModeTree infoTree
  log! s!"  isTermModeTree={isTermMode}"
  unless isTermMode do return none

  let (terms, binderCache) := collectTermsAndBinders infoTree ctx.fileMap
  let pctx : TermParserContext := {
    binderCache
    fileUri := ctx.fileUri
    text := ctx.fileMap
    position
  }

  let steps ← collectTermInfosPure pctx terms
  log! s!"  collectTermInfos returned {steps.length} steps"
  if steps.isEmpty then
    log! s!"  returning none (no steps)"
    return none

  let definitionName := getDefinitionName infoTree
  let dag := buildDag steps position definitionName
  log! s!"  buildDag returned {dag.nodes.size} nodes, initialContext={dag.initialContext.size}"

  return some dag

end LeanDag.DataFlow
