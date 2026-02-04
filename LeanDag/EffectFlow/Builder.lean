import Lean
import Lean.Meta.Basic
import LeanDag.Protocol
import LeanDag.Logging
import LeanDag.Graph
import LeanDag.NameUtils
import LeanDag.EffectFlow.Traverse

/-!
# Effect Flow DAG Builder

This module builds GenericDag structures from effect flow analysis results.
The output has display_style="effectflow" and includes forward/backward
interpretations in node metadata.
-/

open Lean Elab Server Meta
open LeanDag.Graph.MetaKey

namespace LeanDag.EffectFlow.Builder

/-! ## Binding Extraction -/

/-- Determine the binding kind from LocalDecl. -/
def bindingKindFromDecl (decl : LocalDecl) : BindingKind :=
  match decl.binderInfo with
  | .default => if decl.value?.isSome then .letBind else .funParam
  | .implicit | .strictImplicit => .funParam
  | .instImplicit => .funParam

/-- Format a local declaration to LocalBinding for the protocol. -/
def formatBinding (ppCtx : PPContext) (decl : LocalDecl) (_fileUri : String)
    : IO LocalBinding := do
  let typeStr := (← ppExprWithInfos ppCtx decl.type).fmt.pretty
  let valueStr ← decl.value?.mapM fun v => do pure (← ppExprWithInfos ppCtx v).fmt.pretty
  return {
    name := decl.userName.toString
    type := .plain typeStr
    value := valueStr.map AnnotatedTextTree.plain
    id := decl.fvarId.name.toString
    bindingKind := bindingKindFromDecl decl
    isImplicit := decl.binderInfo == .implicit || decl.binderInfo == .strictImplicit
    isInstance := decl.binderInfo == .instImplicit
    navigationLocations := none
  }

/-- Extract function parameters from LocalContext. -/
def extractInitialContext (ppCtx : PPContext) (lctx : LocalContext) (fileUri : String)
    : IO (Array LocalBinding) := do
  let mut bindings : Array LocalBinding := #[]
  for decl in lctx do
    if decl.isAuxDecl || decl.isImplementationDetail then continue
    let binding ← formatBinding ppCtx decl fileUri
    -- Only include function parameters (not let bindings)
    if binding.bindingKind == .funParam then
      bindings := bindings.push binding
  return bindings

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
    (forward, Json.str fwdStr),
    (backward, Json.str bwdStr),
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

/-- Check if an InfoTree contains effectful monadic code.
    Returns true if there are significant effect expressions. -/
def isEffectfulTree (infoTree : InfoTree) : Bool :=
  infoTree.foldInfo (init := false) fun _ info acc =>
    match info with
    | .ofTermInfo termInfo => acc || isSignificantEffectExpr termInfo.expr
    | _ => acc

/-- Compute effect flow DAG from a snapshot and position.
    Returns None if not effectful code or analysis fails.

    Strategy: Find the outermost monadic expression that contains the cursor,
    analyze it fully, then mark which nodes are at/before cursor position. -/
def computeEffectFlowDag (snap : Snapshots.Snapshot) (position : Lsp.Position)
    : RequestM (Option GenericDag) := do
  let doc ← RequestM.readDoc
  let text := doc.meta.text
  let fileUri := doc.meta.uri

  -- Check if this contains effectful code
  unless isEffectfulTree snap.infoTree do
    return none

  -- Collect all significant effect expressions with their positions and ranges
  -- We want to find the outermost one that spans the cursor position
  let candidates := snap.infoTree.foldInfo (init := #[]) fun ctx info acc =>
    match info with
    | .ofTermInfo termInfo =>
      if isSignificantEffectExpr termInfo.expr then
        match info.pos?, info.tailPos? with
        | some startPos, some endPos =>
          let startLsp := text.utf8PosToLspPos startPos
          let endLsp := text.utf8PosToLspPos endPos
          -- Include expressions that start at/before cursor and end at/after cursor
          -- This finds expressions that "contain" the cursor
          if startLsp.line <= position.line && endLsp.line >= position.line then
            acc.push (ctx, termInfo, startLsp, endLsp)
          else acc
        | some startPos, none =>
          let startLsp := text.utf8PosToLspPos startPos
          -- If no end position, just check if it starts before cursor
          if startLsp.line <= position.line then
            acc.push (ctx, termInfo, startLsp, startLsp)
          else acc
        | _, _ => acc
      else acc
    | _ => acc

  -- Sort by start position (ascending) to get outermost first
  -- The outermost expression starts earliest
  let sorted := candidates.insertionSort fun (_, _, s1, _) (_, _, s2, _) =>
    s1.line < s2.line || (s1.line == s2.line && s1.character < s2.character)

  -- Take the first (outermost) candidate
  let some (ctx, termInfo, _, _) := sorted[0]?
    | return none

  -- Collect ALL expressions from InfoTree with their positions
  let allPositionsUnsorted := snap.infoTree.foldInfo (init := #[]) fun _ info arr =>
    match info with
    | .ofTermInfo ti =>
      match info.pos? with
      | some pos => arr.push (ti.expr, pos.byteIdx)
      | none => arr
    | _ => arr

  -- Sort by position (source order) so that position claiming works correctly
  -- When the same expression appears multiple times, earlier occurrences get claimed first
  let allPositions := allPositionsUnsorted.insertionSort fun (_, p1) (_, p2) => p1 < p2

  -- Analyze the full expression, passing positions for lookup during traversal
  let lctx := termInfo.lctx.sanitizeNames.run' {options := {}}
  let nodes ← ctx.runMetaM lctx do
    analyze termInfo.expr lctx allPositions

  -- DEBUG: Log position assignment results
  logToFile s!"[EffectFlow] ========================================="
  logToFile s!"[EffectFlow] === Position Debug ==="
  logToFile s!"[EffectFlow] InfoTree positions: {allPositions.size}, Nodes created: {nodes.size}"

  -- Log InfoTree positions with their head constants (grouped by head constant)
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
  let definitionName := getDefinitionName snap.infoTree

  -- Build the DAG with context
  let ppCtx := ctx.toPPContext lctx

  -- Extract initial context (function parameters)
  let initialContext ← extractInitialContext ppCtx lctx fileUri

  -- Get the definition type (the type of the monadic computation)
  let definitionType ← ctx.runMetaM lctx do
    let ty ← Meta.inferType termInfo.expr
    let tyStr := (← ppExprWithInfos ppCtx ty).fmt.pretty
    return some (AnnotatedTextTree.plain tyStr)

  let dag ← buildEffectDag nodes ppCtx text definitionName definitionType initialContext position

  return some dag

end LeanDag.EffectFlow.Builder
