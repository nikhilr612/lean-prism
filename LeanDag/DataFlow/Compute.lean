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
open LeanDag (logToFile getDefinitionName)
open LeanDag.SearchExpression (CollectedTerm collectTerms findOutermostTerm findCurrentNodeId buildBinderCache)
open LeanDag.DataFlow

namespace LeanDag.DataFlow

/-! # Type Pretty-Printing -/

/-- Pretty-print a type, extracting the return type for function types. -/
def ppGoalType (ctx : ContextInfo) (ppCtx : PPContext) (ty : Expr) : MetaM String := do
  match ty with
  | .forallE name domain body bi =>
    Meta.withLocalDecl name bi domain fun fvar => do
      let goalTy := body.instantiate1 fvar
      let lctx' ← getLCtx
      let ppCtx' := ctx.toPPContext lctx'
      pure (← ppExprWithInfos ppCtx' goalTy).fmt.pretty
  | _ =>
    pure (← ppExprWithInfos ppCtx ty).fmt.pretty

/-! # ProtoNode to ParsedTermStep Conversion -/

/-- Convert a ProtoNode to a ParsedTermStep by enriching with UI information. Pure version. -/
def protoNodeToStepPure (ctx : ContextInfo) (lctx : LocalContext) (ppCtx : PPContext)
    (bindings : List ParsedBinding) (lspPos : Lsp.Position) (node : ProtoNode)
    (expectedType? : Option Expr) (depth : Nat) : IO ParsedTermStep := do
  let exprStr ← ctx.runMetaM lctx do pure (← ppExprWithInfos ppCtx node.expr).fmt.pretty
  let typeStr ← ctx.runMetaM lctx do
    match expectedType? with
    | some ty => ppGoalType ctx ppCtx ty
    | none => ppGoalType ctx ppCtx (← Meta.inferType node.expr)
  return {
    expression := exprStr
    bindings
    expectedType := some typeStr
    isBinder := false
    position := lspPos
    depth
    nodeKind := node.kind
    isComplete := isCompleteExpr node.expr
  }

/-- Convert a ProtoNode to a ParsedTermStep by enriching with UI information. -/
def protoNodeToStep (ctx : ContextInfo) (lctx : LocalContext) (ppCtx : PPContext)
    (bindings : List ParsedBinding) (lspPos : Lsp.Position) (node : ProtoNode)
    (expectedType? : Option Expr) (depth : Nat) : RequestM ParsedTermStep :=
  protoNodeToStepPure ctx lctx ppCtx bindings lspPos node expectedType? depth

/-! # Expression Traversal -/

/-- Recursively traverse an expression using rule-based decomposition.
    Returns a list of (ProtoNode, depth) pairs for all decomposed nodes. -/
partial def traverseExpr (lctx : LocalContext) (e : Expr) (depth : Nat)
    (maxDepth : Nat := 20) : MetaM (List (ProtoNode × Nat)) := do
  if depth >= maxDepth then return []

  match ← findRule e with
  | some rule =>
    match ← rule.decompose e lctx with
    | some result =>
      -- Collect nodes from this decomposition
      let nodesWithDepth := result.nodes.toList.map (·, depth)

      -- Recursively traverse children
      let childResults ← match result.children with
        | some children =>
          children.toList.foldlM (init := []) fun acc child => do
            let childNodes ← traverseExpr lctx child (depth + 1) maxDepth
            return acc ++ childNodes
        | none => pure []

      return nodesWithDepth ++ childResults
    | none => return []
  | none => return []

/-! # Term Info Collection -/

/-- Collect term steps by traversing expressions using rule-based decomposition. Pure version. -/
def collectTermInfosPure (pctx : TermParserContext) (infoTree : InfoTree)
    : IO (List ParsedTermStep) := do
  let rules ← getRules
  let terms := collectTerms infoTree

  logToFile s!"  [collectTermInfosPure] rules.size={rules.size}, terms.size={terms.size}"

  -- Debug: find terms that match rules
  let matchingTerms := terms.filter fun t => anyRuleApplies rules t.termInfo.expr
  logToFile s!"  [collectTermInfosPure] matchingTerms.size={matchingTerms.size}"
  for term in matchingTerms.take 3 do
    let exprKind := term.termInfo.expr.ctorName
    logToFile s!"  [collectTermInfosPure] MATCHING term kind={exprKind}"

  -- Find outermost matching expression using shared utility
  let some term := findOutermostTerm terms pctx.text pctx.position (anyRuleApplies rules ·)
    | do
      logToFile s!"  [collectTermInfosPure] No outermost term found matching rules"
      return []

  let lctx := term.termInfo.lctx.sanitizeNames.run' {options := {}}
  let ppCtx := term.ctx.toPPContext lctx
  let bindings ← formatBindings ppCtx lctx pctx.binderCache pctx.fileUri
  let baseLspPos : Lsp.Position := match term.startPos with
    | some pos => pctx.text.utf8PosToLspPos pos
    | none => ⟨0, 0⟩

  -- Traverse the expression tree using rules
  let nodesWithDepth ← term.ctx.runMetaM lctx do
    traverseExpr lctx term.termInfo.expr 0

  -- Convert ProtoNodes to ParsedTermSteps
  let mut result : List ParsedTermStep := []
  for (node, depth) in nodesWithDepth do
    -- Offset position by depth to differentiate nodes at different levels
    let nodePos : Lsp.Position := ⟨baseLspPos.line + depth, baseLspPos.character⟩
    let step ← protoNodeToStepPure term.ctx lctx ppCtx bindings nodePos node
      term.termInfo.expectedType? depth
    result := step :: result

  return result

/-- Collect term steps by traversing expressions using rule-based decomposition. -/
def collectTermInfos (pctx : TermParserContext) (infoTree : InfoTree)
    : RequestM (List ParsedTermStep) :=
  collectTermInfosPure pctx infoTree

/-! # DAG Construction -/

/-- Sort steps by position (line, then character). -/
def sortByPosition (steps : List ParsedTermStep) : Array ParsedTermStep :=
  steps.toArray.insertionSort fun a b =>
    a.position.line < b.position.line ||
    (a.position.line == b.position.line && a.position.character < b.position.character)

/-- Deduplicate steps by (position, expression). -/
def deduplicateSteps (steps : Array ParsedTermStep) : Array ParsedTermStep := Id.run do
  let mut seen : Std.HashSet (Nat × Nat × String) := {}
  let mut result : Array ParsedTermStep := #[]
  for step in steps do
    let key := (step.position.line, step.position.character, step.expression)
    if !seen.contains key then
      seen := seen.insert key
      result := result.push step
  return result

/-- Build parent relationships for intermediate nodes. -/
def buildIntermediateNodes (steps : Array ParsedTermStep) : Array IntermediateNode := Id.run do
  let mut nodes : Array IntermediateNode := #[]
  let mut parentStack : List (Nat × List ParsedBinding) := []
  let mut lastConditionId : Option Nat := none
  let mut lastConditionPartId : Option Nat := none

  for h : idx in [:steps.size] do
    let step := steps[idx]
    let mut parentId : Option Nat := none
    let mut parentBindings : List ParsedBinding := []
    let mut depth := parentStack.length

    match step.nodeKind with
    | .conditionPart _ =>
      match lastConditionPartId with
      | some pid =>
        parentId := some pid
        depth := nodes[pid]?.map (·.depth + 1) |>.getD depth
        parentBindings := step.bindings
      | none =>
        for (pid, pb) in parentStack do
          if pb.length <= step.bindings.length then
            parentId := some pid; parentBindings := pb; break
      lastConditionPartId := some idx

    | .condition =>
      match lastConditionPartId with
      | some pid =>
        parentId := some pid
        depth := nodes[pid]?.map (·.depth + 1) |>.getD depth
        parentBindings := step.bindings
      | none =>
        for (pid, pb) in parentStack do
          if pb.length <= step.bindings.length then
            parentId := some pid; parentBindings := pb; break
      lastConditionId := some idx
      lastConditionPartId := none

    | .branch _ =>
      parentId := lastConditionId
      depth := lastConditionId.bind (fun i => nodes[i]?) |>.map (·.depth + 1) |>.getD depth
      parentBindings := step.bindings

    | .matchScrutinee =>
      for (pid, pb) in parentStack do
        if pb.length <= step.bindings.length then
          parentId := some pid; parentBindings := pb; break
      lastConditionId := some idx

    | _ =>
      for (pid, pb) in parentStack do
        if pb.length <= step.bindings.length then
          parentId := some pid; parentBindings := pb; break

    nodes := nodes.push {
      nodeKind := step.nodeKind, expression := step.expression
      bindings := step.bindings, parentBindings, expectedType := step.expectedType
      position := step.position, depth, parentId
      isComplete := step.isComplete
    }

    if step.nodeKind.affectsParentStack then
      parentStack := (idx, step.bindings) :: parentStack

  return nodes

/-- Build child map from intermediate nodes. -/
def buildChildrenMap (nodes : Array IntermediateNode) : Std.HashMap Nat (Array Nat) := Id.run do
  let mut childrenMap : Std.HashMap Nat (Array Nat) := {}
  for idx in [:nodes.size] do
    if let some pid := nodes[idx]!.parentId then
      childrenMap := childrenMap.insert pid ((childrenMap.get? pid |>.getD #[]).push idx)
  return childrenMap

/-- Convert intermediate nodes to GraphNodes. -/
def buildGraphNodes (nodes : Array IntermediateNode) (childrenMap : Std.HashMap Nat (Array Nat))
    : Array GraphNode := Id.run do
  let mut graphNodes : Array GraphNode := #[]
  for idx in [:nodes.size] do
    let node := nodes[idx]!
    let children := childrenMap.get? idx |>.getD #[]
    let edges := children.map fun cid =>
      { target := cid, label := nodes[cid]?.map (·.nodeKind.branchLabel) |>.join
        kind := none, attributes := Json.mkObj [] : GraphEdge }
    graphNodes := graphNodes.push {
      id := idx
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
      ]
    }
  return graphNodes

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
    let dedupedSteps := deduplicateSteps (sortByPosition steps)
    let intermediateNodes := buildIntermediateNodes dedupedSteps
    let childrenMap := buildChildrenMap intermediateNodes
    let graphNodes := buildGraphNodes intermediateNodes childrenMap

    return {
      displayStyle := .dataflow
      nodes := graphNodes
      rootNodeId := if graphNodes.isEmpty then none else some 0
      currentNodeId := graphNodes.toList.zipIdx.findSome? fun (gn, idx) =>
        if gn.position.line <= position.line then some idx else none
      initialContext := extractInitialContext intermediateNodes
      definitionName
      definitionType := dedupedSteps[0]?.bind (·.expectedType) |>.map .plain
      orphans := #[]
      metadata := Json.mkObj []
    }

/-! # Main Entry Point -/

/-- Parse term-mode InfoTree and build GenericDag with dataflow display style. Pure version. -/
def computeFunctionalDagPure (infoTree : InfoTree) (position : Lsp.Position)
    (text : FileMap) (fileUri : String) : IO (Option GenericDag) := do
  logToFile s!"computeFunctionalDagPure: position={position}"

  let isTermMode := isTermModeTree infoTree
  logToFile s!"  isTermModeTree={isTermMode}"
  unless isTermMode do return none

  let pctx : TermParserContext := {
    binderCache := buildBinderCache infoTree text
    fileUri
    text
    position
  }

  let steps ← collectTermInfosPure pctx infoTree
  logToFile s!"  collectTermInfos returned {steps.length} steps"
  if steps.isEmpty then
    logToFile s!"  returning none (no steps)"
    return none

  let definitionName := getDefinitionName infoTree
  let dag := buildDag steps position definitionName
  logToFile s!"  buildDag returned {dag.nodes.size} nodes, initialContext={dag.initialContext.size}"

  return some dag

/-- Parse term-mode InfoTree and build GenericDag with dataflow display style. -/
def computeFunctionalDag (snap : Snapshots.Snapshot) (position : Lsp.Position)
    : RequestM (Option GenericDag) := do
  let doc ← RequestM.readDoc
  let text := doc.meta.text
  computeFunctionalDagPure snap.infoTree position text doc.meta.uri

end LeanDag.DataFlow
