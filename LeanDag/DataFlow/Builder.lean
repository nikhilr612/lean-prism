import Lean
import Lean.Meta.Basic
import LeanDag.Protocol
import LeanDag.Graph
import LeanDag.Logging
import LeanDag.DataFlow.Types
import LeanDag.DataFlow.RuleRegistry

/-!
# Functional DAG Builder

Main entry point for building functional DAGs from term-mode Lean code.
Uses the rule-based decomposition system from `LeanDag.DataFlow.RuleRegistry`.
Types and utilities are defined in `LeanDag.DataFlow.Types`.
-/

open Lean Elab Server Meta
open LeanDag (logToFile getDefinitionName)
open LeanDag.Graph.DataFlowKind
open LeanDag.DataFlow.Builder
open LeanDag.DataFlow (NodeKind ProtoNode DecomposeResult Rule findRule getRules anyRuleApplies)

namespace LeanDag.DataFlow.Builder

/-! # NodeKind to BuilderNodeKind Conversion -/

/-- Convert decomposition NodeKind to builder's BuilderNodeKind. -/
def nodeKindToBuilderKind : NodeKind → BuilderNodeKind
  | .binding _ => .letBinding
  | .lambda _ => .lambda
  | .condition => .ifCondition
  | .conditionPart _ => .conditionPart
  | .branch label =>
    if label == "then" then .thenBranch
    else if label == "else" then .elseBranch
    else .matchArm
  | .matchScrutinee => .matchExpr
  | .result => .other

/-- Extract branch label from NodeKind if applicable. -/
def nodeKindBranchLabel : NodeKind → Option String
  | .branch label => some label
  | .conditionPart i => some s!"condition {i + 1}"
  | _ => none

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

/-- Convert a ProtoNode to a ParsedTermStep by enriching with UI information. -/
def protoNodeToStep (ctx : ContextInfo) (lctx : LocalContext) (ppCtx : PPContext)
    (bindings : List ParsedBinding) (lspPos : Lsp.Position) (node : ProtoNode)
    (expectedType? : Option Expr) (depth : Nat) : RequestM ParsedTermStep := do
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
    nodeKind := nodeKindToBuilderKind node.kind
    branchLabel := nodeKindBranchLabel node.kind
    isComplete := isCompleteExpr node.expr
  }

/-! # Term Info Collection -/

/-- Collect significant TermInfo nodes from InfoTree using rule-based decomposition. -/
def collectTermInfos (pctx : TermParserContext) (infoTree : InfoTree)
    : RequestM (List ParsedTermStep) := do
  let rules ← getRules

  -- Collect TermInfos that match any rule
  let rawSteps := infoTree.foldInfo (init := []) fun ctx info acc =>
    match info with
    | .ofTermInfo termInfo =>
      if anyRuleApplies rules termInfo.expr then
        let pos? := info.pos? <|> info.range?.map (·.start) <|> termInfo.stx.getRange?.map (·.start)
        pos?.map (fun pos => (ctx, termInfo, pos) :: acc) |>.getD acc
      else acc
    | _ => acc

  let mut result : List ParsedTermStep := []
  for (ctx, termInfo, pos) in rawSteps do
    let lctx := termInfo.lctx.sanitizeNames.run' {options := {}}
    let ppCtx := ctx.toPPContext lctx
    let bindings ← formatBindings ppCtx lctx pctx.binderCache pctx.fileUri
    let lspPos := pctx.text.utf8PosToLspPos pos

    -- Use rule-based decomposition
    let decompResult? ← ctx.runMetaM lctx do findRule termInfo.expr >>= fun
      | some rule => rule.decompose termInfo.expr lctx
      | none => pure none

    match decompResult? with
    | some decompResult =>
      -- Convert each ProtoNode to a ParsedTermStep
      for h : i in [:decompResult.nodes.size] do
        let node := decompResult.nodes[i]
        let nodePos := ⟨lspPos.line, lspPos.character + i⟩
        let step ← protoNodeToStep ctx lctx ppCtx bindings nodePos node
          termInfo.expectedType? i
        result := step :: result
    | none =>
      -- Fallback: create a single node for the expression
      let exprStr ← ctx.runMetaM lctx do pure (← ppExprWithInfos ppCtx termInfo.expr).fmt.pretty
      let typeStr ← ctx.runMetaM lctx do ppGoalType ctx ppCtx (← Meta.inferType termInfo.expr)
      result := {
        expression := exprStr, bindings, expectedType := some typeStr
        isBinder := termInfo.isBinder, position := lspPos, depth := 0
        nodeKind := .other, isComplete := isCompleteExpr termInfo.expr
      } :: result

  return result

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
    | .conditionPart =>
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

    | .ifCondition =>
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

    | .thenBranch | .elseBranch =>
      parentId := lastConditionId
      depth := lastConditionId.bind (fun i => nodes[i]?) |>.map (·.depth + 1) |>.getD depth
      parentBindings := step.bindings

    | .matchExpr =>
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
      isComplete := step.isComplete, branchLabel := step.branchLabel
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
      { target := cid, label := nodes[cid]?.bind (·.branchLabel)
        kind := none, attributes := Json.mkObj [] : GraphEdge }
    graphNodes := graphNodes.push {
      id := idx
      content := .plain node.expression
      kind := node.nodeKind.toGraphKind
      position := node.position
      edges, parent := node.parentId, depth := node.depth
      metadata := Json.mkObj [
        ("bindings_before", bindingsToJson (node.parentBindings.map (·.binding)).toArray),
        ("bindings_after", bindingsToJson (node.bindings.map (·.binding)).toArray),
        ("new_binding_indices", Json.arr (newBindingIndices node.parentBindings node.bindings |>.map toJson)),
        ("expected_type", node.expectedType.getD ""),
        ("is_complete", node.isComplete),
        ("branch_label", node.branchLabel.getD "")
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

/-- Parse term-mode InfoTree and build GenericDag with dataflow display style. -/
def computeFunctionalDag (snap : Snapshots.Snapshot) (position : Lsp.Position)
    : RequestM (Option GenericDag) := do
  let doc ← RequestM.readDoc
  let text := doc.meta.text

  logToFile s!"computeFunctionalDag: position={position}"

  let isTermMode := isTermModeTree snap.infoTree
  logToFile s!"  isTermModeTree={isTermMode}"
  unless isTermMode do return none

  let pctx : TermParserContext := {
    binderCache := buildBinderCache snap.infoTree text
    fileUri := doc.meta.uri
    text
  }

  let steps ← collectTermInfos pctx snap.infoTree
  logToFile s!"  collectTermInfos returned {steps.length} steps"
  if steps.isEmpty then
    logToFile s!"  returning none (no steps)"
    return none

  let definitionName := getDefinitionName snap.infoTree
  let dag := buildDag steps position definitionName
  logToFile s!"  buildDag returned {dag.nodes.size} nodes, initialContext={dag.initialContext.size}"

  return some dag

end LeanDag.DataFlow.Builder
