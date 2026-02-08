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
    (node : EffectNode) (fuel : Nat := nodes.size) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    node.position <|> (node.parent >>= idToIdx.get? >>= fun idx =>
      if h : idx < nodes.size then findAncestorPosition nodes idToIdx nodes[idx] fuel
      else none)

def assignPositions (nodes : Array EffectNode) (allPositions : Array ExprPosition)
    : IO (Array EffectNode) := do
  if nodes.isEmpty then return nodes

  let childrenMap := buildChildrenMap nodes
  let some rootIdx := nodes.findIdx? (·.parent.isNone) | return nodes

  let mut result := nodes
  let mut claimed : Std.HashSet Nat := {}
  let mut occurrences : Std.HashMap Name Nat := {}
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
        let occIdx := occurrences.get? name |>.getD 0
        occurrences := occurrences.insert name (occIdx + 1)
        let matching := allPositions.filter fun pos =>
          pos.expr.getAppFn.constName? == some name && !claimed.contains pos.startOffset
        if let some pos := matching[occIdx]? then
          result := result.set! nodeIdx { node with position := some pos.startOffset, endPosition := pos.endOffset }
          claimed := claimed.insert pos.startOffset
      for idx in childrenMap.get? result[nodeIdx]!.id |>.getD #[] do
        queue := queue.push idx

  let idToIdx := result.zipIdx.foldl (init := ({} : Std.HashMap Nat Nat)) fun m (node, idx) =>
    m.insert node.id idx
  result := result.map fun node =>
    if node.position.isSome then node
    else { node with position := findAncestorPosition result idToIdx node }

  return result.map fun node =>
    let childRefs := childrenMap.get? node.id |>.getD #[] |>.filterMap fun idx =>
      if idx < result.size then
        let childId := result[idx]!.id
        if node.children.any (·.childId == childId) then none
        else some { childId, edgeKind := "dataFlow" : ChildRef }
      else none
    { node with children := node.children ++ childRefs }

def findCurrentNode (nodes : Array EffectNode) (position : Lsp.Position) (text : FileMap)
    : Option Nat :=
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
