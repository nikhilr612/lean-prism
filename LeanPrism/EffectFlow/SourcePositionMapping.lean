import Lean
import Std.Data.HashMap
import LeanPrism.EffectFlow.EffectNodeTypes
import LeanPrism.EffectFlow.MonadEffectRules
import LeanPrism.SearchExpression

open Lean Elab Server
open LeanPrism.EffectFlow
open LeanPrism.SearchExpression (CollectedTerm collectTerms)

namespace LeanPrism.EffectFlow

def buildChildrenMap (nodes : Array EffectNode) : Std.HashMap Nat (Array Nat) :=
  nodes.zipIdx.foldl (init := {}) fun map (node, idx) =>
    match node.parent with
    | some pid => map.insert pid ((map.get? pid |>.getD #[]).push idx)
    | none => map

def findAncestorPosition (nodes : Array EffectNode) (idToIdx : Std.HashMap Nat Nat)
    (node : EffectNode) (fuel : Nat := nodes.size) : Option (Nat × Option Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match node.position with
    | some pos => some (pos, node.endPosition)
    | none => node.parent >>= idToIdx.get? >>= fun idx =>
      if h : idx < nodes.size then findAncestorPosition nodes idToIdx nodes[idx] fuel
      else none

def assignPositions (nodes : Array EffectNode) (allPositions : Array ExprPosition)
    : IO (Array EffectNode) := do
  if nodes.isEmpty then return nodes

  let childrenMap := buildChildrenMap nodes
  let some rootIdx := nodes.findIdx? (·.parent.isNone) | return nodes

  let mut result := nodes
  let mut claimed : Std.HashSet Nat := {}
  let mut queue : Array Nat := #[rootIdx]
  let mut visited : Std.HashSet Nat := {}

  while !queue.isEmpty do
    let nodeIdx := queue[0]!
    queue := queue.eraseIdx! 0
    if visited.contains nodeIdx then continue
    visited := visited.insert nodeIdx

    if nodeIdx < result.size then
      let node := result[nodeIdx]!
      if let some name := node.displayExpr.getAppFn.constName? then
        -- Find first unclaimed position with matching const name (positions are sorted by source order)
        let matching := allPositions.filter fun pos =>
          pos.expr.getAppFn.constName? == some name && !claimed.contains pos.startOffset
        if let some pos := matching[0]? then
          result := result.set! nodeIdx { node with position := some pos.startOffset, endPosition := pos.endOffset }
          claimed := claimed.insert pos.startOffset
      for idx in childrenMap.get? result[nodeIdx]!.id |>.getD #[] do
        queue := queue.push idx

  let idToIdx := result.zipIdx.foldl (init := ({} : Std.HashMap Nat Nat)) fun m (node, idx) =>
    m.insert node.id idx
  result := result.map fun node =>
    if node.position.isSome then node
    else match findAncestorPosition result idToIdx node with
      | some (pos, endPos) => { node with position := some pos, endPosition := endPos }
      | none => node

  return result.map fun node =>
    let childRefs := childrenMap.get? node.id |>.getD #[] |>.filterMap fun idx =>
      if idx < result.size then
        let childId := result[idx]!.id
        if node.children.any (·.childId == childId) then none
        else some { childId, edgeKind := "dataFlow" : ChildRef }
      else none
    { node with children := node.children ++ childRefs }

/-- Check if a node's source range contains the cursor position.
    Uses the pattern from Lean 4's `hoverableInfoAtM?`. -/
private def effectNodeContainsCursor (node : EffectNode) (text : FileMap) (cursor : Lsp.Position) : Bool :=
  match node.position with
  | none => false
  | some startOffset =>
    let cursorPos := text.lspPosToUtf8Pos cursor
    match node.endPosition with
    | some endOffset =>
      startOffset <= cursorPos.byteIdx && cursorPos.byteIdx < endOffset
    | none =>
      let lspPos := text.utf8PosToLspPos ⟨startOffset⟩
      lspPos.line == cursor.line && lspPos.character <= cursor.character

/-- Compute the size of a node's source range (for preferring more specific nodes). -/
private def effectNodeRangeSize (node : EffectNode) : Nat :=
  match node.position, node.endPosition with
  | some start, some stop => stop - start
  | _, _ => 0

/-- Find the current node ID based on cursor position using range containment.
    Uses the pattern from Lean 4's `hoverableInfoAtM?`:
    1. Find all nodes whose range contains the cursor
    2. Prefer the smallest (most specific) node -/
def findCurrentNode (nodes : Array EffectNode) (position : Lsp.Position) (text : FileMap)
    : Option Nat :=
  let containing := nodes.filter (effectNodeContainsCursor · text position)
  if containing.isEmpty then
    -- Fallback: find the last node whose start position is at or before cursor line
    let best := nodes.foldl (init := none) fun best node =>
      match node.position with
      | some byteOffset =>
        let lspPos := text.utf8PosToLspPos ⟨byteOffset⟩
        if lspPos.line <= position.line then
          match best with
          | some (_, bestLine) => if lspPos.line >= bestLine then some (node.id, lspPos.line) else best
          | none => some (node.id, lspPos.line)
        else best
      | none => best
    best.map (·.1)
  else
    -- Prefer smallest (most specific) node
    let best := containing.foldl (init := none) fun best node =>
      let size := effectNodeRangeSize node
      match best with
      | some (_, bestSize) => if size < bestSize || (size == 0 && bestSize == 0) then some (node.id, size) else best
      | none => some (node.id, size)
    best.map (·.1)

def isEffectfulAtPosition (tree : InfoTree) (fileMap : FileMap) (position : Lsp.Position) : Bool :=
  let terms := collectTerms tree
  terms.any fun t =>
    if !isMonadicExpr t.termInfo.expr then false
    else
      match t.startPos, t.endPos with
      | some startPos, some endPos =>
        let startLsp := fileMap.utf8PosToLspPos startPos
        let endLsp := fileMap.utf8PosToLspPos endPos
        startLsp.line <= position.line && endLsp.line >= position.line
      | some startPos, none =>
        let startLsp := fileMap.utf8PosToLspPos startPos
        startLsp.line <= position.line
      | none, some endPos =>
        let endLsp := fileMap.utf8PosToLspPos endPos
        endLsp.line >= position.line
      | none, none => false

end LeanPrism.EffectFlow
