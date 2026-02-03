import Lean
import Std.Data.HashMap
import LeanDag.EffectFlow.RuleRegistry
import LeanDag.EffectFlow.MonadPatterns
import LeanDag.Logging

/-!
# Effect Flow Expression Traversal

This module analyzes expressions for monadic effects using registered rules.

## Traversal Strategy
1. Find the highest-priority matching rule for an expression
2. Apply the rule to get effect analysis results
3. Recursively process children
4. Build a flat array of analyzed nodes

## Position Assignment
After traversal, positions are assigned via BFS from root to ensure outer binds
claim positions before inner ones. This fixes mismatches from post-order node creation.
-/

open Lean Meta

namespace LeanDag.EffectFlow

/-! ## Types -/

/-- A node produced during traversal. -/
structure EffectNode where
  id : Nat
  expr : Expr
  displayExpr : Expr
  lctx : LocalContext
  kind : String
  forwardOutput : String := ""
  givenBack : String := ""
  stateEffect : String := "none"
  forwardDesc : String := ""
  backwardDesc : String := ""
  position : Option Nat := none
  children : Array (Nat × String × Option String) := #[]
  parent : Option Nat := none
  depth : Nat := 0
  fromUnfolding : Bool := false
  extraMetadata : List (String × String) := []
  deriving Inhabited

/-- State maintained during traversal. -/
structure TraverseState where
  nodes : Array EffectNode := #[]
  nextId : Nat := 0
  depth : Nat := 0
  maxDepth : Nat := 100
  allPositions : Array (Expr × Nat) := #[]
  inUnfolding : Bool := false
  deriving Inhabited

abbrev TraverseM := StateT TraverseState MetaM

/-! ## Helpers -/

def getHeadConstName (e : Expr) : Option Name :=
  match e.getAppFn with
  | .const n _ => some n
  | _ => none

def ppOptExpr (lctx : LocalContext) (e? : Option Expr) : MetaM String := do
  match e? with
  | some expr => withLCtx lctx (← getLocalInstances) do pure (toString (← Meta.ppExpr expr))
  | none => pure ""

/-! ## Traversal -/

partial def analyzeExpr (e : Expr) (lctx : LocalContext) (parentId : Option Nat := none)
    : TraverseM (Option Nat) := do
  let state ← get
  if state.depth >= state.maxDepth then return none

  match ← findRule e with
  | none => defaultRecurse e lctx parentId
  | some rule =>
    match ← rule.analyze e lctx with
    | none => defaultRecurse e lctx parentId
    | some result => createNode e lctx parentId result

where
  createNode (e : Expr) (lctx : LocalContext) (parentId : Option Nat) (result : AnalyzeResult)
      : TraverseM (Option Nat) := do
    let state ← get
    let nodeId := state.nextId
    modify fun s => { s with nextId := s.nextId + 1, depth := s.depth + 1 }

    let childInfos ← result.children.foldlM (init := #[]) fun acc (childExpr, edgeKind, edgeLabel) => do
      match ← analyzeExpr childExpr lctx (some nodeId) with
      | some childId => return acc.push (childId, edgeKind, edgeLabel)
      | none => return acc

    modify fun s => { s with depth := s.depth - 1 }

    let node : EffectNode := {
      id := nodeId
      expr := e
      displayExpr := result.displayExpr.getD e
      lctx := lctx
      kind := result.kind
      forwardOutput := ← ppOptExpr lctx result.forwardOutput
      givenBack := ← ppOptExpr lctx result.givenBack
      stateEffect := result.stateEffect.toString
      forwardDesc := result.forwardDesc
      backwardDesc := result.backwardDesc
      children := childInfos
      parent := parentId
      depth := state.depth
      fromUnfolding := state.inUnfolding
      extraMetadata := result.extraMetadata
    }
    modify fun s => { s with nodes := s.nodes.push node }
    return some nodeId

  tryUnfoldAndAnalyze (e : Expr) (lctx : LocalContext) (parentId : Option Nat)
      : TraverseM (Option Nat) := do
    let state ← get
    if state.depth > 1 then return none

    let headFn := e.getAppFn
    let args := e.getAppArgs
    let some (name, us) := headFn.constName?.map (·, headFn.constLevels!) | return none

    if name.isAnonymous || name.isNum || name.hasMacroScopes then return none

    let some constInfo := (← getEnv).find? name | return none
    match constInfo with
    | .defnInfo val =>
      let body := (val.value.instantiateLevelParams val.levelParams us).beta args
      let wasInUnfolding := state.inUnfolding
      modify fun s => { s with inUnfolding := true }
      let result ← analyzeExpr body lctx parentId
      modify fun s => { s with inUnfolding := wasInUnfolding }
      return result
    | _ => return none

  defaultRecurse (e : Expr) (lctx : LocalContext) (parentId : Option Nat) : TraverseM (Option Nat) := do
    match e with
    | .app _ _ =>
      if let some result := ← tryUnfoldAndAnalyze e lctx parentId then
        return some result
      let fnId? ← analyzeExpr e.getAppFn lctx parentId
      let mut firstArgId? : Option Nat := none
      for arg in e.getAppArgs do
        if let some id := ← analyzeExpr arg lctx parentId then
          if firstArgId?.isNone then firstArgId? := some id
      return firstArgId?.orElse (fun () => fnId?)

    | .const .. => tryUnfoldAndAnalyze e lctx parentId

    | .lam name ty body bi =>
      let fvarId ← mkFreshFVarId
      let lctx' := lctx.mkLocalDecl fvarId name ty bi
      modify fun s => { s with depth := s.depth + 1 }
      let result ← analyzeExpr (body.instantiate1 (.fvar fvarId)) lctx' parentId
      modify fun s => { s with depth := s.depth - 1 }
      return result

    | .letE name ty value body _ =>
      let _ ← analyzeExpr value lctx parentId
      let fvarId ← mkFreshFVarId
      let lctx' := lctx.mkLetDecl fvarId name ty value
      modify fun s => { s with depth := s.depth + 1 }
      let result ← analyzeExpr (body.instantiate1 (.fvar fvarId)) lctx' parentId
      modify fun s => { s with depth := s.depth - 1 }
      return result

    | .mdata _ inner => analyzeExpr inner lctx parentId
    | _ => return none

/-! ## Position Assignment -/

/-- Build map from parent ID to array of child indices. -/
def buildChildrenMap (nodes : Array EffectNode) : Std.HashMap Nat (Array Nat) := Id.run do
  let mut result : Std.HashMap Nat (Array Nat) := {}
  for h : i in [:nodes.size] do
    let node := nodes[i]
    if let some parentId := node.parent then
      let existing := result.get? parentId |>.getD #[]
      result := result.insert parentId (existing.push i)
  return result

/-- Remove duplicate (name, offset) pairs from positions. -/
def deduplicatePositions (positions : Array (Expr × Nat)) : Array (Expr × Nat) := Id.run do
  let mut result : Array (Expr × Nat) := #[]
  let mut seen : Std.HashSet (Name × Nat) := {}
  for (expr, offset) in positions do
    if let some name := getHeadConstName expr then
      if !seen.contains (name, offset) then
        result := result.push (expr, offset)
        seen := seen.insert (name, offset)
  return result

/-- Find the nth occurrence of a name in positions that hasn't been claimed. -/
def findNthPosition (positions : Array (Expr × Nat)) (name : Name) (n : Nat)
    (claimed : Std.HashSet Nat) : Option Nat :=
  let matching := positions.filter fun (e, _) => getHeadConstName e == some name
  matching.foldl (init := (0, none)) (fun (count, result) (_, offset) =>
    if result.isSome then (count, result)
    else if count == n && !claimed.contains offset then (count, some offset)
    else (count + 1, result)
  ) |>.2

/-- State for BFS position assignment. -/
structure PositionState where
  nodes : Array EffectNode
  claimed : Std.HashSet Nat := {}
  occurrences : Std.HashMap Name Nat := {}
  parentClaimed : Std.HashMap Nat (Std.HashSet Name) := {}

/-- Process a single node during position assignment. -/
def processNodePosition (state : PositionState) (nodeIdx : Nat)
    (positions : Array (Expr × Nat)) : IO PositionState := do
  if nodeIdx >= state.nodes.size then return state

  let node := state.nodes[nodeIdx]!
  let displayName := getHeadConstName node.displayExpr

  -- Skip nodes from unfolded code
  if node.fromUnfolding then
    logToFile s!"[EffectFlow]   Node {node.id} ({node.kind}): SKIPPED (fromUnfolding=true)"
    return state

  -- Skip if parent already claimed this name
  match node.parent, displayName with
  | some pid, some name =>
    if state.parentClaimed.get? pid |>.map (·.contains name) |>.getD false then
      logToFile s!"[EffectFlow]   Node {node.id} ({node.kind}): SKIPPED (parent already claimed {name})"
      return state
  | _, _ => pure ()

  -- Try to claim position
  let some name := displayName | return state
  let occIdx := state.occurrences.get? name |>.getD 0
  let occurrences := state.occurrences.insert name (occIdx + 1)

  match findNthPosition positions name occIdx state.claimed with
  | some offset =>
    logToFile s!"[EffectFlow]   Node {node.id} ({node.kind}): displayHead={name} occIdx={occIdx} -> byte {offset}"
    let nodes := state.nodes.set! nodeIdx { node with position := some offset }
    let claimed := state.claimed.insert offset
    let existingNames := state.parentClaimed.get? node.id |>.getD {}
    let parentClaimed := state.parentClaimed.insert node.id (existingNames.insert name)
    return { nodes, claimed, occurrences, parentClaimed }
  | none =>
    logToFile s!"[EffectFlow]   Node {node.id} ({node.kind}): displayHead={name} occIdx={occIdx} -> NOT FOUND"
    let existingNames := state.parentClaimed.get? node.id |>.getD {}
    let parentClaimed := state.parentClaimed.insert node.id (existingNames.insert name)
    return { state with occurrences, parentClaimed }

/-- Add missing children to nodes based on parent relationships. -/
def rebuildChildren (nodes : Array EffectNode) (childrenMap : Std.HashMap Nat (Array Nat))
    : Array EffectNode :=
  nodes.mapIdx fun _ node =>
    let childIndices := childrenMap.get? node.id |>.getD #[]
    let existingIds := node.children.map (·.1)
    let newChildren := childIndices.foldl (init := node.children) fun acc idx =>
      if idx < nodes.size then
        let childId := nodes[idx]!.id
        if existingIds.contains childId then acc
        else acc.push (childId, "dataFlow", none)
      else acc
    { node with children := newChildren }

/-- Assign positions to nodes via BFS from root. -/
def assignPositionsInTreeOrder (nodes : Array EffectNode)
    (allPositions : Array (Expr × Nat)) : IO (Array EffectNode) := do
  if nodes.isEmpty then return nodes

  let positions := deduplicatePositions allPositions
  let childrenMap := buildChildrenMap nodes

  let some rootIdx := nodes.findIdx? (·.parent.isNone) | return nodes
  logToFile s!"[EffectFlow] assignPositionsInTreeOrder: {nodes.size} nodes, rootIdx={rootIdx}"

  for (expr, offset) in positions do
    if let some n := getHeadConstName expr then
      logToFile s!"[EffectFlow]   allPositions: byte {offset} -> {n}"

  -- BFS traversal
  let mut state : PositionState := { nodes }
  let mut queue : Array Nat := #[rootIdx]
  let mut visited : Std.HashSet Nat := {}

  while !queue.isEmpty do
    let nodeIdx := queue[0]!
    queue := queue.eraseIdx! 0

    if visited.contains nodeIdx then continue
    visited := visited.insert nodeIdx

    if nodeIdx < state.nodes.size then
      state ← processNodePosition state nodeIdx positions
      let childIndices := childrenMap.get? state.nodes[nodeIdx]!.id |>.getD #[]
      for idx in childIndices do
        queue := queue.push idx

  return rebuildChildren state.nodes childrenMap

/-! ## Entry Point -/

def analyze (e : Expr) (lctx : LocalContext)
    (allPositions : Array (Expr × Nat) := #[])
    (maxDepth : Nat := 100) : MetaM (Array EffectNode) := do
  let (_, state) ← analyzeExpr e lctx |>.run { maxDepth, allPositions }
  assignPositionsInTreeOrder state.nodes allPositions

/-! ## Utilities -/

def isSignificantEffectExpr (e : Expr) : Bool :=
  MonadPatterns.isMonadBind e ||
  MonadPatterns.isStateGet e ||
  MonadPatterns.isStatePut e ||
  MonadPatterns.isStateModify e ||
  MonadPatterns.isThrow e ||
  MonadPatterns.isCatch e ||
  MonadPatterns.isPure e

end LeanDag.EffectFlow
