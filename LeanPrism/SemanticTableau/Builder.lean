import Lean
import LeanPrism.Protocol
import LeanPrism.Logging
import LeanPrism.SemanticTableau.InfoTreeParser
import LeanPrism.SemanticTableau.DiffComputation

open Lean Elab

namespace LeanPrism.SemanticTableau

open LeanPrism.SemanticTableau.InfoTreeParser
open LeanPrism.SemanticTableau (TacticProofState.diff)
open LeanPrism (getBlockName getBlockKind)
open scoped LeanPrism

/-- Array of (range, diagnostic info) pairs from diagnosticsRef or MessageLog. -/
abbrev DiagnosticsArray := Array (Lsp.Range × LeanPrism.DiagnosticInfo)

/-- Check if position A is >= position B (line then character). -/
def positionGe (a b : Lsp.Position) : Bool :=
  a.line > b.line || (a.line == b.line && a.character >= b.character)

/-- Check if position A is < position B (line then character). -/
def positionLt (a b : Lsp.Position) : Bool :=
  a.line < b.line || (a.line == b.line && a.character < b.character)

/-- Check if any error diagnostic overlaps with a source range. -/
def rangeHasErrorDiagnostics (diagnostics : DiagnosticsArray) (range : SourceRange) : Bool :=
  diagnostics.any fun (diagRange, info) =>
    info.severity == .error &&
    positionGe diagRange.start range.start && positionLt diagRange.start range.stop

/-- Extract diagnostics that overlap with a given source range. -/
def extractDiagnosticsForRange (diagnostics : DiagnosticsArray) (range : SourceRange)
    : Array LeanPrism.DiagnosticInfo :=
  diagnostics.filterMap fun (diagRange, info) =>
    -- Check if diagnostic start is within node's source range [start, stop)
    if positionGe diagRange.start range.start && positionLt diagRange.start range.stop then
      some info
    else
      none

/-- A single node in the proof DAG: one tactic application producing one goal -/
structure ExpandedStep where
  tacticString : String
  position : SourceRange
  goalBefore : ParsedGoal
  goalAfter : Option ParsedGoal  -- None means goal completed
  hypothesisDependencies : List String
  deriving Inhabited

def ExpandedStep.isNoOp (step : ExpandedStep) : Bool :=
  match step.goalAfter with
  | some goalAfter => goalAfter.mvarId == step.goalBefore.mvarId
  | none => false

/-- Expand steps so each resulting goal gets its own node -/
def expandSteps (steps : List ParsedStep) : List ExpandedStep :=
  steps.flatMap fun step =>
    if step.goalsAfter.isEmpty then
      -- Goal completed
      [{ tacticString := step.tacticString
         position := step.position
         goalBefore := step.goalBefore
         goalAfter := none
         hypothesisDependencies := step.hypothesisDependencies }]
    else
      -- One node per resulting goal
      step.goalsAfter.map fun goalAfter =>
        { tacticString := step.tacticString
          position := step.position
          goalBefore := step.goalBefore
          goalAfter := some goalAfter
          hypothesisDependencies := step.hypothesisDependencies }

def GenericDag.buildProof (steps : List ParsedStep) (cursorPos : Lsp.Position)
    (blockName : Option String := none)
    (blockKind : Option String := none)
    (diagnostics : DiagnosticsArray := #[]) : IO GenericDag := do
  -- Debug: always log diagnostic count
  LeanPrism.logImpl "Builder" s!"buildProof: {steps.length} steps, {diagnostics.size} diagnostics"
  if steps.isEmpty then return { displayStyle := .proof, nodes := #[], metadata := Json.mkObj [] }

  let expandedSteps := expandSteps steps
  let filteredSteps := expandedSteps.filter fun step =>
    !step.isNoOp || rangeHasErrorDiagnostics diagnostics step.position
  let stepsArray := filteredSteps.toArray

  -- Map from goal ID to the node that produces it
  -- Skip no-op nodes where goalAfter == goalBefore to avoid self-references
  let goalToProducer : Std.HashMap String Nat := Id.run do
    let mut m : Std.HashMap String Nat := {}
    for h : idx in [:stepsArray.size] do
      let step := stepsArray[idx]
      if let some goalAfter := step.goalAfter then
        -- Only register if this is not a no-op (goal actually changed)
        if goalAfter.mvarId != step.goalBefore.mvarId then
          m := m.insert goalAfter.mvarId.name.toString idx
    return m

  -- Find parent for each node (the node that produced this node's goalBefore)
  -- Also filter out self-references as an extra safety check
  let parentOf : Array (Option Nat) := stepsArray.mapIdx fun idx step =>
    match goalToProducer.get? step.goalBefore.mvarId.name.toString with
    | some parentIdx => if parentIdx == idx then none else some parentIdx
    | none => none

  -- Build children lists
  let childrenOf : Array (List Nat) := Id.run do
    let mut result : Array (List Nat) := stepsArray.map (fun _ => [])
    for h : childIdx in [:parentOf.size] do
      if let some parentIdx := parentOf[childIdx] then
        if parentIdx < result.size then
          result := result.modify parentIdx (childIdx :: ·)
    return result

  -- Calculate depths
  let depths : Array Nat := Id.run do
    let mut result := stepsArray.map (fun _ => 0)
    for h : idx in [:stepsArray.size] do
      let mut depth := 0
      let mut current := idx
      let mut visited : Std.HashSet Nat := {}
      while true do
        if visited.contains current then break
        visited := visited.insert current
        match parentOf[current]? with
        | some (some p) =>
          depth := depth + 1
          current := p
        | _ => break
      result := result.set! idx depth
    return result

  -- Build nodes with diagnostics
  let nodes : Array GraphNode ← stepsArray.mapIdxM fun idx step => do
    let goalBefore := step.goalBefore.obligation
    let goalAfter := step.goalAfter.map (·.obligation)
    let hypsBefore := (step.goalBefore.hypotheses.filter (·.name != "")).toArray
    let hypsAfter := match step.goalAfter with
      | some g => (g.hypotheses.filter (·.name != "")).toArray
      | none => hypsBefore

    let hypIdsBefore : Std.HashSet String := Std.HashSet.ofArray (hypsBefore.map (·.id))
    let newHypothesisIndices := Id.run do
      let mut result : Array Nat := #[]
      for h : i in [:hypsAfter.size] do
        let hyp := hypsAfter[i]!
        if !hypIdsBefore.contains hyp.id then
          result := result.push i
      return result

    let goalsAfterArray := match goalAfter with
      | some g => #[g]
      | none => #[]

    let rawStateBefore : TacticProofState := { goals := #[goalBefore], hypotheses := hypsBefore }
    let rawStateAfter : TacticProofState := { goals := goalsAfterArray, hypotheses := hypsAfter }
    let proofState := TacticProofState.diff rawStateBefore rawStateAfter

    let childIds := (childrenOf[idx]?.getD []).toArray
    let edges := childIds.map fun childId =>
      { target := childId, label := none, kind := none, attributes := Json.mkObj [] : GraphEdge }

    let metadata := Json.mkObj [
      ("proof_state", toJson proofState),
      ("new_hypothesis_indices", Json.arr (newHypothesisIndices.map fun i => toJson i)),
      ("hypothesis_dependencies", Json.arr (step.hypothesisDependencies.toArray.map fun s => Json.str s)),
      ("referenced_theorems", Json.arr #[])
    ]

    -- Extract diagnostics for this node's source range
    let nodeDiagnostics := extractDiagnosticsForRange diagnostics step.position

    return {
      id := idx,
      content := .plain step.tacticString,
      kind := some "tactic",
      position := step.position.start,
      edges := edges,
      parent := parentOf[idx]?.join,
      depth := depths[idx]?.getD 0,
      metadata := metadata,
      diagnostics := nodeDiagnostics : GraphNode }

  let rootCandidates := nodes.toList.filterMap fun n =>
    if n.parent.isNone then some n.id else none
  let (root, orphans) := match rootCandidates with
    | [] => (none, #[])
    | r :: rest => (some r, rest.toArray)

  let currentNodeId : Option Nat := Id.run do
    let mut best : Option Nat := none
    let mut bestPos : Lsp.Position := ⟨0, 0⟩
    for h : i in [:nodes.size] do
      let node := nodes[i]
      let pos := node.position
      if pos.line < cursorPos.line || (pos.line == cursorPos.line && pos.character <= cursorPos.character) then
        if best.isNone || pos.line > bestPos.line || (pos.line == bestPos.line && pos.character > bestPos.character) then
          best := some node.id
          bestPos := pos
    return best

  let initialGoalType := stepsArray[0]?.map (·.goalBefore.obligation.type)
  let initialHypotheses : Array LocalBinding := stepsArray[0]?.map (fun step =>
    step.goalBefore.hypotheses.toArray.filterMap fun h =>
      if h.name.isEmpty || h.isProofTerm then none
      else some {
        name := h.name
        type := h.type
        value := h.value
        id := h.id
        bindingKind := .funParam
        isImplicit := h.isImplicit
        isInstance := h.isInstance
        navigationLocations := h.navigationLocations
      }) |>.getD #[]

  return {
    displayStyle := .proof,
    nodes := nodes,
    rootNodeId := root,
    orphans := orphans,
    currentNodeId := currentNodeId,
    blockName := blockName,
    blockKind := blockKind,
    blockOutput := initialGoalType,
    blockInput := initialHypotheses,
    metadata := Json.mkObj [] }

end LeanPrism.SemanticTableau
