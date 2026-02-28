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

/-- Check whether a diagnostic's range overlaps with a node's range.
    Two ranges overlap when each starts before the other ends. -/
def rangeOverlapsDiagnostic (nodeRange diagRange : Lsp.Range) : Bool :=
  diagRange.start < nodeRange.end && nodeRange.start < diagRange.end ||
  (nodeRange.start == nodeRange.end && diagRange.start <= nodeRange.start && nodeRange.start <= diagRange.end) ||
  (diagRange.start == diagRange.end && nodeRange.start <= diagRange.start && diagRange.start <= nodeRange.end)

/-- Byte size of an LSP range via FileMap. Returns `none` for zero-width ranges
    so they always lose to real ranges in comparisons. -/
def lspRangeByteSize? (text : FileMap) (range : Lsp.Range) : Option Nat :=
  if range.start == range.end then none
  else
    let startOff := (text.lspPosToUtf8Pos range.start).byteIdx
    let endOff := (text.lspPosToUtf8Pos range.end).byteIdx
    some (endOff - startOff)

/-- Distance between a diagnostic range and a node range in bytes.
    Returns 0 if they overlap. -/
private def rangDistance (text : FileMap) (nodeRange diagRange : Lsp.Range) : Nat :=
  let nodeStart := (text.lspPosToUtf8Pos nodeRange.start).byteIdx
  let nodeEnd := (text.lspPosToUtf8Pos nodeRange.end).byteIdx
  let diagStart := (text.lspPosToUtf8Pos diagRange.start).byteIdx
  let diagEnd := (text.lspPosToUtf8Pos diagRange.end).byteIdx
  if diagEnd <= nodeStart then nodeStart - diagEnd
  else if nodeEnd <= diagStart then diagStart - nodeEnd
  else 0

/-- Assign each diagnostic to exactly one node — the one with the smallest overlapping range.
    Ties broken by depth (deeper wins). Unmatched diagnostics go to the nearest node by position.
    Returns an array of diagnostic arrays, indexed by node position. -/
def assignDiagnosticsToNodes (text : FileMap) (nodeRanges : Array (Lsp.Range × Nat))
    (diagnostics : DiagnosticsArray) : Array (Array LeanPrism.DiagnosticInfo) :=
  Id.run do
    let n := nodeRanges.size
    let mut result : Array (Array LeanPrism.DiagnosticInfo) := (Array.range n).map fun _ => #[]
    for (diagRange, diagInfo) in diagnostics do
      let mut bestIdx : Option Nat := none
      let mut bestSize : Option Nat := none
      let mut bestDepth : Nat := 0
      for i in [:n] do
        let (nodeRange, nodeDepth) := nodeRanges[i]!
        if rangeOverlapsDiagnostic nodeRange diagRange then
          let size := lspRangeByteSize? text nodeRange
          let isBetter := match bestIdx with
            | none => true
            | some _ => match size, bestSize with
              | some s, some bs => s < bs || (s == bs && nodeDepth > bestDepth)
              | some _, none => true
              | none, some _ => false
              | none, none => nodeDepth > bestDepth
          if isBetter then
            bestIdx := some i
            bestSize := size
            bestDepth := nodeDepth
      if bestIdx.isNone then
        let mut nearestIdx : Option Nat := none
        let mut nearestDist : Nat := 0
        for i in [:n] do
          let (nodeRange, _) := nodeRanges[i]!
          let dist := rangDistance text nodeRange diagRange
          match nearestIdx with
          | none =>
            nearestIdx := some i
            nearestDist := dist
          | some _ =>
            if dist < nearestDist then
              nearestIdx := some i
              nearestDist := dist
        bestIdx := nearestIdx
      if let some idx := bestIdx then
        result := result.modify idx (·.push diagInfo)
    return result

/-- A single node in the proof DAG: one tactic application producing one goal -/
structure ExpandedStep where
  tacticString : String
  position : Lsp.Range
  goalBefore : ParsedGoal
  goalAfter : Option ParsedGoal
  hypothesisDependencies : List String
  elaborationTimeNs : Nat := 0
  elaborationHeartbeats : Nat := 0
  deriving Inhabited

/-- Expand steps so each resulting goal gets its own node -/
def expandSteps (steps : List ParsedStep) : List ExpandedStep :=
  steps.flatMap fun step =>
    if step.goalsAfter.isEmpty then
      [{ tacticString := step.tacticString
         position := step.position
         goalBefore := step.goalBefore
         goalAfter := none
         hypothesisDependencies := step.hypothesisDependencies
         elaborationTimeNs := step.elaborationTimeNs
         elaborationHeartbeats := step.elaborationHeartbeats }]
    else
      step.goalsAfter.map fun goalAfter =>
        { tacticString := step.tacticString
          position := step.position
          goalBefore := step.goalBefore
          goalAfter := some goalAfter
          hypothesisDependencies := step.hypothesisDependencies
          elaborationTimeNs := step.elaborationTimeNs
          elaborationHeartbeats := step.elaborationHeartbeats }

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

def GenericDag.buildProof (steps : List ParsedStep) (cursorPos : Lsp.Position) (text : FileMap)
    (blockName : Option String := none) (blockKind : Option String := none)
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

  let excludingChildren (metric : ExpandedStep → Nat) : Array Nat :=
    let inclusive := keptIndices.map fun oldIdx => metric stepsArray[oldIdx]!
    inclusive.mapIdx fun newIdx total =>
      let childTotal := ((childrenOf[newIdx]?.getD []).map fun c => inclusive[c]?.getD 0).foldl (· + ·) 0
      total - childTotal

  let selfTimeNs := excludingChildren (·.elaborationTimeNs)
  let selfHeartbeats := excludingChildren (·.elaborationHeartbeats)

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

      let isComplete := step.goalAfter.isNone

      let baseFields := [
        ("proof_state", toJson proofState),
        ("is_complete", toJson isComplete),
        ("new_hypothesis_indices", Json.arr (newHypothesisIndices.map fun i => toJson i)),
        ("hypothesis_dependencies", Json.arr (step.hypothesisDependencies.toArray.map fun s => Json.str s)),
      ]
      let selfNs := selfTimeNs[newIdx]?.getD 0
      let selfHb := selfHeartbeats[newIdx]?.getD 0
      let metricsEntries :=
        (if selfNs > 0 then [("tactic_self_elaboration_ns", toJson selfNs)] else []) ++
        (if selfHb > 0 then [("tactic_self_elaboration_heartbeats", toJson selfHb)] else [])
      let metricsFields := if metricsEntries.isEmpty then [] else [("metrics", Json.mkObj metricsEntries)]
      let metadata := Json.mkObj (baseFields ++ metricsFields)

      result := result.push {
        id := newIdx,
        content := .plain step.tacticString,
        kind := some "tactic",
        position := step.position.start,
        edges := edges,
        parent := newParentOf[newIdx]?.join,
        depth := depths[newIdx]?.getD 0,
        metadata := metadata,
        diagnostics := #[] }
    return result

  let nodeRanges : Array (Lsp.Range × Nat) := keptIndices.mapIdx fun newIdx oldIdx =>
    let step := stepsArray[oldIdx]!
    (step.position, depths[newIdx]?.getD 0)
  let assignedDiags := assignDiagnosticsToNodes text nodeRanges diagnostics
  let nodes := nodes.mapIdx fun i node =>
    let diags := assignedDiags[i]?.getD #[]
    let hasError := diags.any fun d => d.severity == .error
    let updatedMeta := if hasError then
      match node.metadata with
      | .obj fields => .obj (fields.insert "is_complete" (toJson false))
      | other => other
    else node.metadata
    { node with diagnostics := diags, metadata := updatedMeta }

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
