import Lean
import Lean.Meta.Basic
import LeanDag.Protocol
import LeanDag.Logging
import LeanDag.SearchExpression
import LeanDag.NameUtils
import LeanDag.EffectFlow.Traverse

/-!
# Effect Flow DAG Computation

Main entry point for computing effect flow DAGs from monadic Lean code.
-/

open Lean Elab Server Meta
open LeanDag.SearchExpression (CollectedTerm collectTerms collectExprPositions findOutermostTerm extractFunctionParams)
open LeanDag.EffectFlow

namespace LeanDag.EffectFlow

/-! ## Node Conversion -/

/-- Convert an EffectNode to a protocol GraphNode. -/
def effectNodeToGraphNode (node : EffectNode) (ppCtx : PPContext) (text : FileMap)
    : IO GraphNode := do
  -- Pretty-print the display expression using the node's local context
  let nodePpCtx := { ppCtx with lctx := node.lctx }
  let exprStr := (← ppExprWithInfos nodePpCtx node.displayExpr).fmt.pretty

  -- Build metadata with Aeneas-style forward/backward interpretations
  -- Priority: use pretty-printed expression if available, else symbolic description
  let fwdStr := if node.forwardOutput.isEmpty then node.forwardDesc else node.forwardOutput
  let bwdStr := if node.givenBack.isEmpty then node.backwardDesc else node.givenBack

  let baseMetadata : List (String × Json) := [
    -- Main forward/backward for display
    ("forward", Json.str fwdStr),
    ("backward", Json.str bwdStr),
    -- Additional Aeneas-style metadata
    ("stateEffect", Json.str node.stateEffect),
    ("forwardOutput", Json.str node.forwardOutput),
    ("givenBack", Json.str node.givenBack),
    ("forwardDesc", Json.str node.forwardDesc),
    ("backwardDesc", Json.str node.backwardDesc),
    -- Whether this node came from unfolding a function definition
    ("fromUnfolding", Json.bool node.fromUnfolding)
  ]
  let extraMetadata := node.extraMetadata.map fun (k, v) => (k, Json.str v)
  let metadata := Json.mkObj (baseMetadata ++ extraMetadata)

  -- Convert children to edges
  let edges := node.children.map fun (childId, edgeKind, edgeLabel) =>
    { target := childId
      label := edgeLabel
      kind := some edgeKind
      attributes := Json.mkObj [] : GraphEdge }

  -- Convert position
  let position := node.position.map fun byteOffset =>
    text.utf8PosToLspPos ⟨byteOffset⟩

  return {
    id := node.id
    content := .plain exprStr
    kind := node.kind
    position := position.getD ⟨0, 0⟩
    edges := edges
    parent := node.parent
    depth := node.depth
    metadata := metadata
  }

/-! ## DAG Building -/

/-- Build a GenericDag from effect analysis results. -/
def buildEffectDag (nodes : Array EffectNode) (ppCtx : PPContext) (text : FileMap)
    (definitionName : Option String) (definitionType : Option AnnotatedTextTree)
    (initialContext : Array LocalBinding) (cursorPosition : Lsp.Position)
    : IO GenericDag := do
  -- Convert all nodes
  let graphNodes ← nodes.mapM fun node => effectNodeToGraphNode node ppCtx text

  -- Find root node (first node with no parent) - return node ID, not array index
  let rootNodeId := (nodes.find? fun n => n.parent.isNone).map (·.id)

  -- Find current node: the last node whose position is at/before cursor
  -- Return node ID, not array index
  let currentNodeId := Id.run do
    let mut bestNode : Option EffectNode := none
    let mut bestLine : Nat := 0
    for h : i in [:nodes.size] do
      let node := nodes[i]
      if let some byteOffset := node.position then
        let lspPos := text.utf8PosToLspPos ⟨byteOffset⟩
        if lspPos.line <= cursorPosition.line then
          if bestNode.isNone || lspPos.line >= bestLine then
            bestNode := some node
            bestLine := lspPos.line
    bestNode.map (·.id)

  logToFile s!"[EffectFlow] --- currentNodeId selection ---"
  logToFile s!"[EffectFlow]   Cursor at line {cursorPosition.line + 1}"
  logToFile s!"[EffectFlow]   Selected currentNodeId: {currentNodeId.map toString |>.getD "none"}"
  if let some nodeId := currentNodeId then
    if let some node := nodes.find? (·.id == nodeId) then
      logToFile s!"[EffectFlow]   Selected node kind: {node.kind}"

  return {
    displayStyle := .effectflow
    definitionName := definitionName
    definitionType := definitionType
    initialContext := initialContext
    nodes := graphNodes
    rootNodeId := rootNodeId
    currentNodeId := currentNodeId
    orphans := #[]
    metadata := Json.mkObj []
  }

/-! ## Main Entry Point -/

/-- Check if any rule applies to the expression. Pure version. -/
def anyRuleApplies (rules : Array EffectRule) (e : Expr) : Bool :=
  rules.any fun r => r.appliesTo e

/-- Check if expression is a truly effectful monadic operation.
    Only bind, state ops, throw, and catch indicate monadic code.
    if-then-else and pure can appear in non-monadic code. -/
def isMonadicExpr (e : Expr) : Bool :=
  isMonadBind e || isStateGet e || isStatePut e || isStateModify e || isThrow e || isCatch e

/-- Check if an InfoTree contains effectful monadic code.
    Returns true only if there are actual monadic operations (bind, state, throw/catch),
    not just if-then-else or pure which can appear in non-monadic code. -/
def isEffectfulTree (infoTree : InfoTree) : IO Bool := do
  let terms := collectTerms infoTree
  return terms.any fun t => isMonadicExpr t.termInfo.expr

/-- Compute effect flow DAG from an InfoTree and position. Pure version.
    Returns None if not effectful code or analysis fails.

    Strategy: Find the outermost monadic expression that contains the cursor,
    analyze it fully, then mark which nodes are at/before cursor position. -/
def computeEffectFlowDagPure (infoTree : InfoTree) (position : Lsp.Position) (text : FileMap)
    : IO (Option GenericDag) := do
  let rules ← getRules

  -- Collect terms and find outermost matching expression
  let terms := collectTerms infoTree
  let some term := findOutermostTerm terms text position (anyRuleApplies rules ·)
    | return none

  -- Collect all expression positions for position claiming during traversal
  let allPositions := collectExprPositions infoTree

  -- Analyze the full expression
  let lctx := term.termInfo.lctx.sanitizeNames.run' {options := {}}
  let nodes ← term.ctx.runMetaM lctx do
    analyze term.termInfo.expr lctx allPositions

  -- DEBUG: Log position assignment results
  logToFile s!"[EffectFlow] ========================================="
  logToFile s!"[EffectFlow] === Position Debug ==="
  logToFile s!"[EffectFlow] InfoTree positions: {allPositions.size}, Nodes created: {nodes.size}"

  logToFile s!"[EffectFlow] --- InfoTree positions (sorted by line) ---"
  for (expr, byteOffset) in allPositions do
    let lspPos := text.utf8PosToLspPos ⟨byteOffset⟩
    let headName := match expr.getAppFn with
      | .const n _ => toString n
      | .fvar id => s!"fvar:{id.name}"
      | other => s!"other:{other.ctorName}"
    logToFile s!"[EffectFlow]   byte {byteOffset} (line {lspPos.line + 1}): {headName}"

  logToFile s!"[EffectFlow] --- Node position results ---"
  let nodesWithPos := nodes.filter (·.position.isSome)
  let nodesWithoutPos := nodes.filter (·.position.isNone)
  for node in nodes do
    let posStr := match node.position with
      | some p =>
        let lspPos := text.utf8PosToLspPos ⟨p⟩
        s!"line {lspPos.line + 1} (byte {p})"
      | none => "NONE"
    logToFile s!"[EffectFlow]   Node {node.id} ({node.kind}): pos={posStr}"

  logToFile s!"[EffectFlow] --- Summary ---"
  logToFile s!"[EffectFlow]   Nodes with positions: {nodesWithPos.size}/{nodes.size}"
  if nodesWithoutPos.size > 0 then
    logToFile s!"[EffectFlow]   MISSING positions for: {nodesWithoutPos.map (fun n => s!"{n.id}({n.kind})") |> Array.toList |> String.intercalate ", "}"
  logToFile s!"[EffectFlow] Cursor: line {position.line + 1}"
  logToFile s!"[EffectFlow] ========================================="

  if nodes.isEmpty then
    return none

  -- Get definition name from InfoTree
  let definitionName := getDefinitionName infoTree

  -- Build the DAG with context
  let ppCtx := term.ctx.toPPContext lctx

  -- Extract initial context (function parameters)
  let initialContext ← extractFunctionParams ppCtx lctx

  -- Get the definition type (the type of the monadic computation)
  let definitionType ← term.ctx.runMetaM lctx do
    let ty ← Meta.inferType term.termInfo.expr
    let tyStr := (← ppExprWithInfos ppCtx ty).fmt.pretty
    return some (AnnotatedTextTree.plain tyStr)

  let dag ← buildEffectDag nodes ppCtx text definitionName definitionType initialContext position

  return some dag

/-- Compute effect flow DAG from a snapshot and position.
    Returns None if not effectful code or analysis fails.

    Strategy: Find the outermost monadic expression that contains the cursor,
    analyze it fully, then mark which nodes are at/before cursor position. -/
def computeEffectFlowDag (snap : Snapshots.Snapshot) (position : Lsp.Position)
    : RequestM (Option GenericDag) := do
  let doc ← RequestM.readDoc
  let text := doc.meta.text
  computeEffectFlowDagPure snap.infoTree position text

end LeanDag.EffectFlow
