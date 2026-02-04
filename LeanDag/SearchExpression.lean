import Lean
import LeanDag.Protocol

/-!
# Expression Search Utilities

Shared utilities for searching and extracting expressions from Lean's InfoTree.
Used by DataFlow, EffectFlow, and SemanticTableau display styles.
-/

open Lean Elab Server

namespace LeanDag.SearchExpression

/-! ## Term Collection -/

/-- A collected term from the InfoTree with position information. -/
structure CollectedTerm where
  ctx : ContextInfo
  termInfo : TermInfo
  startPos : Option String.Pos.Raw
  endPos : Option String.Pos.Raw

/-- Collect all TermInfo nodes from an InfoTree with their positions. -/
def collectTerms (infoTree : InfoTree) : Array CollectedTerm :=
  infoTree.foldInfo (init := #[]) fun ctx info acc =>
    match info with
    | .ofTermInfo termInfo =>
      acc.push { ctx, termInfo, startPos := info.pos?, endPos := info.tailPos? }
    | _ => acc

/-- Collect all expressions with their byte positions, sorted by position. -/
def collectExprPositions (infoTree : InfoTree) : Array (Expr × Nat) :=
  let unsorted := infoTree.foldInfo (init := #[]) fun _ info arr =>
    match info with
    | .ofTermInfo ti =>
      match info.pos? with
      | some pos => arr.push (ti.expr, pos.byteIdx)
      | none => arr
    | _ => arr
  unsorted.insertionSort fun (_, p1) (_, p2) => p1 < p2

/-! ## Outermost Expression Finding -/

/-- Filter and sort candidates by position, returning the outermost (earliest). -/
private def selectOutermost (candidates : Array (CollectedTerm × Lsp.Position × Lsp.Position))
    : Option CollectedTerm :=
  let sorted := candidates.insertionSort fun (_, s1, _) (_, s2, _) =>
    s1.line < s2.line || (s1.line == s2.line && s1.character < s2.character)
  sorted[0]?.map (·.1)

/-- Check if a term's position range contains the cursor position. -/
private def containsCursor (term : CollectedTerm) (text : FileMap) (cursor : Lsp.Position)
    : Option (CollectedTerm × Lsp.Position × Lsp.Position) :=
  match term.startPos, term.endPos with
  | some startPos, some endPos =>
    let startLsp := text.utf8PosToLspPos startPos
    let endLsp := text.utf8PosToLspPos endPos
    if startLsp.line <= cursor.line && endLsp.line >= cursor.line then
      some (term, startLsp, endLsp)
    else none
  | some startPos, none =>
    let startLsp := text.utf8PosToLspPos startPos
    if startLsp.line <= cursor.line then
      some (term, startLsp, startLsp)
    else none
  | _, _ => none

/-- Find the outermost expression matching a predicate, containing the cursor position. -/
def findOutermostTerm (terms : Array CollectedTerm) (text : FileMap) (cursor : Lsp.Position)
    (ruleApplies : Expr → Bool) : Option CollectedTerm := Id.run do
  let mut candidates : Array (CollectedTerm × Lsp.Position × Lsp.Position) := #[]
  for term in terms do
    if ruleApplies term.termInfo.expr then
      if let some c := containsCursor term text cursor then
        candidates := candidates.push c
  selectOutermost candidates

/-! ## Current Node Selection -/

/-- Find the current node ID based on cursor position.
    Returns the ID of the last node whose position is at or before the cursor. -/
def findCurrentNodeId (nodes : Array GraphNode) (cursor : Lsp.Position) : Option Nat := Id.run do
  let mut bestNode : Option GraphNode := none
  let mut bestLine : Nat := 0
  for node in nodes do
    if node.position.line <= cursor.line then
      if bestNode.isNone || node.position.line >= bestLine then
        bestNode := some node
        bestLine := node.position.line
  bestNode.map (·.id)

/-! ## Binder Cache -/

/-- Cache mapping FVarId to its source position, built once per InfoTree. -/
abbrev BinderCache := Std.HashMap FVarId Lsp.Position

/-- Build a cache of binder positions by traversing InfoTree once.
    Used for efficient goto-definition on hypotheses/bindings. -/
def buildBinderCache (infoTree : InfoTree) (text : FileMap) : BinderCache :=
  infoTree.foldInfo (init := {}) fun _ctx info cache =>
    match info with
    | .ofTermInfo { isBinder := true, expr := .fvar fvarId .., .. } =>
      info.range?.map (fun r => cache.insert fvarId (text.utf8PosToLspPos r.start)) |>.getD cache
    | _ => cache

/-! ## Binding Formatting -/

/-- Determine the binding kind from LocalDecl. -/
def bindingKindFromDecl (decl : LocalDecl) : BindingKind :=
  match decl.binderInfo with
  | .default => if decl.value?.isSome then .letBind else .funParam
  | .implicit | .strictImplicit => .funParam
  | .instImplicit => .funParam

/-- Format a local declaration to LocalBinding for the protocol. -/
def formatLocalBinding (ppCtx : PPContext) (decl : LocalDecl)
    (binderCache : BinderCache := {}) (fileUri : String := "") : IO LocalBinding := do
  let typeStr := (← ppExprWithInfos ppCtx decl.type).fmt.pretty
  let valueStr ← decl.value?.mapM fun v => do pure (← ppExprWithInfos ppCtx v).fmt.pretty
  let navLoc := binderCache.get? decl.fvarId |>.map fun pos =>
    { definition := some { uri := fileUri, position := pos } : PreresolvedNavigationTargets }
  return {
    name := decl.userName.toString
    type := .plain typeStr
    value := valueStr.map AnnotatedTextTree.plain
    id := decl.fvarId.name.toString
    bindingKind := bindingKindFromDecl decl
    isImplicit := decl.binderInfo == .implicit || decl.binderInfo == .strictImplicit
    isInstance := decl.binderInfo == .instImplicit
    navigationLocations := navLoc
  }

/-- Extract function parameters from LocalContext. -/
def extractFunctionParams (ppCtx : PPContext) (lctx : LocalContext)
    (binderCache : BinderCache := {}) (fileUri : String := "") : IO (Array LocalBinding) := do
  let mut bindings : Array LocalBinding := #[]
  for decl in lctx do
    if decl.isAuxDecl || decl.isImplementationDetail then continue
    let binding ← formatLocalBinding ppCtx decl binderCache fileUri
    if binding.bindingKind == .funParam then
      bindings := bindings.push binding
  return bindings

end LeanDag.SearchExpression
