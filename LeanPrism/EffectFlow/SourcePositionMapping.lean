import Lean
import LeanPrism.EffectFlow.EffectNodeTypes
import LeanPrism.EffectFlow.MonadEffectRules
import LeanPrism.SearchExpression

open Lean Elab Server
open LeanPrism.EffectFlow
open LeanPrism.SearchExpression (CollectedTerm collectTerms)

namespace LeanPrism.EffectFlow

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
