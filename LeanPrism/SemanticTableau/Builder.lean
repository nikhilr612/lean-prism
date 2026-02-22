import Lean
import LeanPrism.Protocol
import LeanPrism.SemanticTableau.InfoTreeParser
import LeanPrism.SemanticTableau.DiffComputation

open Lean Elab Server

namespace LeanPrism.SemanticTableau

open LeanPrism.SemanticTableau.InfoTreeParser
open LeanPrism (getBlockName getBlockKind TacticProofState.diff)
open scoped LeanPrism

def hasTacticInfoAtPosition (tree : InfoTree) (fileMap : FileMap) (position : Lsp.Position) : Bool :=
  let hoverPos := fileMap.lspPosToUtf8Pos position
  !(goalsAt? tree fileMap hoverPos).isEmpty

/-- Array of (range, diagnostic info) pairs from diagnosticsRef or MessageLog. -/
abbrev DiagnosticsArray := Array (Lsp.Range × LeanPrism.DiagnosticInfo)

/-- Extract diagnostics that overlap with a given source range. -/
def extractDiagnosticsForRange (diagnostics : DiagnosticsArray) (range : Lsp.Range)
    : Array LeanPrism.DiagnosticInfo :=
  let isZeroWidth := range.start == range.«end»
  diagnostics.filterMap fun (diagRange, info) =>
    let startsInRange := diagRange.start >= range.start
    let endsInRange := if isZeroWidth
                       then diagRange.start <= range.«end»
                       else diagRange.start < range.«end»
    if startsInRange && endsInRange then
      some info
    else
      none

/-- A single node in the proof DAG: one tactic application producing one goal -/
structure ExpandedStep where
  tacticString : String
  position : Lsp.Range
  goalBefore : ParsedGoal
  goalAfter : Option ParsedGoal
  hypothesisDependencies : List String
  deriving Inhabited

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

/-- Steps at the same source range with the same tactic but different goals before
    represent parallel applications of the same tactic (e.g. via `<;>`)
    and should collapse into a single graph node. -/
def computeMergeTarget (steps : Array ExpandedStep) : Array Nat := Id.run do
  let mut target := Array.range steps.size
  let mut groups : Std.HashMap (Lsp.Range × String) (Array Nat) := {}
  for idx in [:steps.size] do
    let step := steps[idx]!
    let key := (step.position, step.tacticString)
    let existing := (groups.get? key).getD #[]
    groups := groups.insert key (existing.push idx)
  for (_, members) in groups.toList do
    if members.size > 1 then
      let goalIds := members.map fun i => steps[i]!.goalBefore.mvarId
      let hasDistinctGoals := goalIds.toList.eraseDups.length > 1
      if hasDistinctGoals then
        let representative := members[0]!
        for i in [1:members.size] do
          target := target.set! members[i]! representative
  return target

def GenericDag.buildProof (steps : List ParsedStep) (cursorPos : Lsp.Position)
    (blockName : Option String := none)
    (blockKind : Option String := none)
    (diagnostics : DiagnosticsArray := #[]) : GenericDag :=
  if steps.isEmpty then { displayStyle := .proof, nodes := #[], metadata := Json.mkObj [] } else

  let expandedSteps := expandSteps steps
  let stepsArray := expandedSteps.toArray

  let mergeTarget := computeMergeTarget stepsArray

  let (_, parentOf) : Std.HashMap MVarId Nat × Array (Option Nat) := Id.run do
    let mut goalToProducer : Std.HashMap MVarId Nat := {}
    let mut parents : Array (Option Nat) := #[]
    for h : idx in [:stepsArray.size] do
      let step := stepsArray[idx]
      let resolvedIdx := mergeTarget[idx]!
      let parent := goalToProducer.get? step.goalBefore.mvarId
        |>.filter (· != resolvedIdx)
      parents := parents.push parent
      if let some goalAfter := step.goalAfter then
        goalToProducer := goalToProducer.insert goalAfter.mvarId resolvedIdx
    return (goalToProducer, parents)

  let parentOf := parentOf

  let keptIndices : Array Nat := Id.run do
    let mut kept : Array Nat := #[]
    for idx in [:stepsArray.size] do
      if mergeTarget[idx]! == idx then kept := kept.push idx
    return kept

  let oldToNew : Std.HashMap Nat Nat := Id.run do
    let mut m : Std.HashMap Nat Nat := {}
    for newIdx in [:keptIndices.size] do
      m := m.insert keptIndices[newIdx]! newIdx
    return m

  let childrenOf : Array (List Nat) := Id.run do
    let mut result : Array (List Nat) := keptIndices.map (fun _ => [])
    for oldChildIdx in [:stepsArray.size] do
      if let some oldParentIdx := (parentOf[oldChildIdx]?.join) then
        let resolvedParent := mergeTarget[oldParentIdx]!
        let resolvedChild := mergeTarget[oldChildIdx]!
        match (oldToNew.get? resolvedParent, oldToNew.get? resolvedChild) with
        | (some newParent, some newChild) =>
          if !(result[newParent]!.contains newChild) then
            result := result.modify newParent (newChild :: ·)
        | _ => pure ()
    return result

  let newParentOf : Array (Option Nat) := keptIndices.map fun oldIdx =>
    (parentOf[oldIdx]?.join).bind fun oldParent =>
      oldToNew.get? (mergeTarget[oldParent]!)

  let depths : Array Nat := Id.run do
    let mut result := keptIndices.map (fun _ => 0)
    for newIdx in [:keptIndices.size] do
      let mut depth := 0
      let mut current := newIdx
      let mut visited : Std.HashSet Nat := {}
      while true do
        if visited.contains current then break
        visited := visited.insert current
        match newParentOf[current]? with
        | some (some p) =>
          depth := depth + 1
          current := p
        | _ => break
      result := result.set! newIdx depth
    return result

  let nodes : Array GraphNode := Id.run do
    let mut result : Array GraphNode := #[]
    for newIdx in [:keptIndices.size] do
      let oldIdx := keptIndices[newIdx]!
      let step := stepsArray[oldIdx]!
      let hypsBefore := step.goalBefore.hypotheses.filter (·.name.isDisplayableName)
      let hypsAfter := match step.goalAfter with
        | some g => g.hypotheses.filter (·.name.isDisplayableName)
        | none => hypsBefore

      let hypIdsBefore : Std.HashSet String := Std.HashSet.ofArray (hypsBefore.map (·.id))
      let newHypothesisIndices := Id.run do
        let mut indices : Array Nat := #[]
        for h : i in [:hypsAfter.size] do
          let hyp := hypsAfter[i]!
          if !hypIdsBefore.contains hyp.id then
            indices := indices.push i
        return indices

      let goalsAfter := match step.goalAfter with
        | some g => #[g.toGoalState]
        | none => #[]

      let rawStateBefore : TacticProofState := { goals := #[step.goalBefore.toGoalState], hypotheses := hypsBefore }
      let rawStateAfter : TacticProofState := { goals := goalsAfter, hypotheses := hypsAfter }
      let proofState := TacticProofState.diff rawStateBefore rawStateAfter

      let childIds := (childrenOf[newIdx]?.getD []).toArray
      let edges := childIds.map fun childId =>
        { target := childId, label := none, kind := none, attributes := Json.mkObj [] : GraphEdge }

      let nodeDiagnostics := extractDiagnosticsForRange diagnostics step.position
      let hasError := nodeDiagnostics.any fun d => d.severity == .error
      let isComplete := step.goalAfter.isNone && !hasError

      let metadata := Json.mkObj [
        ("proof_state", toJson proofState),
        ("is_complete", toJson isComplete),
        ("new_hypothesis_indices", Json.arr (newHypothesisIndices.map fun i => toJson i)),
        ("hypothesis_dependencies", Json.arr (step.hypothesisDependencies.toArray.map fun s => Json.str s)),
      ]

      result := result.push {
        id := newIdx,
        content := .plain step.tacticString,
        kind := some "tactic",
        position := step.position.start,
        edges := edges,
        parent := newParentOf[newIdx]?.join,
        depth := depths[newIdx]?.getD 0,
        metadata := metadata,
        diagnostics := nodeDiagnostics }
    return result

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

  let firstStep : Option ExpandedStep := keptIndices[0]?.bind fun oi => stepsArray[oi]?
  let initialGoalType := firstStep.map (·.goalBefore.type)
  let initialHypotheses : Array LocalBinding := firstStep.map (fun step =>
    step.goalBefore.hypotheses.filterMap fun h =>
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

  {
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
