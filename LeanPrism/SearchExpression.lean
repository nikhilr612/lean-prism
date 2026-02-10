import Lean
import LeanPrism.Protocol

/-!
# Expression Search Utilities

Shared utilities for searching and extracting expressions from Lean's InfoTree.
Used by DataFlow, EffectFlow, and SemanticTableau display styles.
-/

open Lean Elab Server

namespace LeanPrism.SearchExpression

/-! ## Pretty-Printing -/

/-- Pretty-print an expression to a string using the given PPContext. -/
def ppExprStr (ppCtx : PPContext) (e : Expr) : IO String :=
  return (← ppExprWithInfos ppCtx e).fmt.pretty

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

/-- Collect terms and expression positions (with optional end positions) in a single InfoTree traversal. -/
def collectTermsAndPositions (infoTree : InfoTree)
    : Array CollectedTerm × Array (Expr × Nat × Option Nat) :=
  let (terms, unsorted) := infoTree.foldInfo (init := (#[], #[])) fun ctx info (terms, positions) =>
    match info with
    | .ofTermInfo termInfo =>
      let terms' := terms.push { ctx, termInfo, startPos := info.pos?, endPos := info.tailPos? }
      let positions' := match info.pos? with
        | some pos =>
          let endPos := info.tailPos?.map (·.byteIdx)
          positions.push (termInfo.expr, pos.byteIdx, endPos)
        | none => positions
      (terms', positions')
    | _ => (terms, positions)
  (terms, unsorted.insertionSort fun (_, p1, _) (_, p2, _) => p1 < p2)

/-! ## Outermost Expression Finding -/

/-- Select the outermost term by position.
    The outermost term has the earliest start position (outermost expressions start first).
    For terms with the same start position, prefer the one with the latest end position. -/
private def selectOutermost (candidates : Array CollectedTerm) : Option CollectedTerm :=
  if candidates.isEmpty then none
  else if candidates.size == 1 then candidates[0]?
  else
    -- Sort by start position (earliest first), then by end position (latest first)
    let sorted := candidates.insertionSort fun t1 t2 =>
      match t1.startPos, t2.startPos with
      | some p1, some p2 =>
        if p1.byteIdx != p2.byteIdx then p1.byteIdx < p2.byteIdx
        else match t1.endPos, t2.endPos with
          | some e1, some e2 => e1.byteIdx > e2.byteIdx
          | some _, none => true
          | none, some _ => false
          | none, none => false
      | some _, none => true
      | none, some _ => false
      | none, none => false
    sorted[0]?

/-- Check if a term's position range contains the cursor position.
    For terms without startPos, uses endPos to check if the expression covers the cursor line. -/
private def containsCursor (term : CollectedTerm) (text : FileMap) (cursor : Lsp.Position)
    : Option CollectedTerm :=
  match term.startPos, term.endPos with
  | some startPos, some endPos =>
    let startLsp := text.utf8PosToLspPos startPos
    let endLsp := text.utf8PosToLspPos endPos
    if startLsp.line <= cursor.line && endLsp.line >= cursor.line then some term else none
  | some startPos, none =>
    let startLsp := text.utf8PosToLspPos startPos
    if startLsp.line <= cursor.line then some term else none
  | none, some endPos =>
    -- For synthetic expressions without startPos, check if endPos covers cursor line
    let endLsp := text.utf8PosToLspPos endPos
    if endLsp.line >= cursor.line then some term else none
  | none, none => none

/-- Check if a term's start position is at or before the cursor line -/
private def startsBeforeCursor (term : CollectedTerm) (text : FileMap) (cursor : Lsp.Position) : Bool :=
  match term.startPos with
  | some startPos => (text.utf8PosToLspPos startPos).line <= cursor.line
  | none => false

/-- Check if an expression is a match/casesOn expression or an elaboration lambda wrapping one. -/
private partial def isMatchLikeExpr (e : Expr) : Bool :=
  let e := Expr.consumeMData e
  match e.getAppFn with
  | .const (.str _ s) _ => s == "casesOn" || s == "recOn" || s.startsWith "match_"
  | _ => match e with
    | .lam name _ body _ =>
      let nameStr := name.toString
      let isSynthetic := nameStr == "x" || nameStr == "a" ||
        (nameStr.startsWith "x_" || nameStr.startsWith "a_") && (nameStr.drop 2).all Char.isDigit ||
        nameStr.contains "._hyg." || nameStr.contains "._@."
      isSynthetic && isMatchLikeExpr body
    | _ => false

/-- Check if term `outer` positionally contains term `inner` (outer's range encloses inner's).
    For match expressions without startPos, we check if they have the same or larger endPos,
    since elaborated matches often lack start positions but share end positions with their bodies. -/
private def positionContains (outer inner : CollectedTerm) : Bool :=
  match outer.startPos, outer.endPos, inner.startPos, inner.endPos with
  | some outerStart, some outerEnd, some innerStart, some innerEnd =>
    outerStart.byteIdx <= innerStart.byteIdx && outerEnd.byteIdx >= innerEnd.byteIdx &&
    (outerStart.byteIdx < innerStart.byteIdx || outerEnd.byteIdx > innerEnd.byteIdx)
  | some outerStart, none, some innerStart, _ =>
    outerStart.byteIdx <= innerStart.byteIdx
  | none, some outerEnd, some _, some innerEnd =>
    -- Match without startPos but with endPos that covers inner's end
    outerEnd.byteIdx >= innerEnd.byteIdx
  | _, _, _, _ => false

/-- Find the outermost expression matching a predicate, containing the cursor position.
    Uses expression containment to determine hierarchy when position info is incomplete.
    For monadic expressions, source positions may only cover the immediate syntax, not
    continuations. We include all terms that start at or before the cursor line.
    Additionally, if the found term is inside a match expression, prefer the match. -/
def findOutermostTerm (terms : Array CollectedTerm) (text : FileMap) (cursor : Lsp.Position)
    (ruleApplies : Expr → Bool) : Option CollectedTerm :=
  -- Include terms where rule applies AND term starts at or before cursor line
  let candidates := terms.filter fun term =>
    ruleApplies term.termInfo.expr && startsBeforeCursor term text cursor
  match selectOutermost candidates with
  | none => none
  | some best =>
    -- Look for match expressions that positionally contain the best candidate
    let matchCandidates := terms.filter fun term =>
      isMatchLikeExpr term.termInfo.expr &&
      ruleApplies term.termInfo.expr &&
      positionContains term best
    -- If we found containing matches, prefer the outermost one
    match selectOutermost matchCandidates with
    | some matchTerm =>
      dbg_trace s!"findOutermostTerm: found enclosing match, using it instead of {best.termInfo.expr.ctorName}"
      some matchTerm
    | none => some best

/-! ## Current Node Selection -/

/-- Check if a node's source range contains the cursor position.
    Uses the pattern from Lean 4's `hoverableInfoAtM?` in `Lean/Server/InfoUtils.lean`. -/
private def nodeContainsCursor (node : GraphNode) (text : FileMap) (cursor : Lsp.Position) : Bool :=
  let hasRealPosition := node.position.line != 0 || node.position.character != 0
  if !hasRealPosition then false
  else
    let cursorPos := text.lspPosToUtf8Pos cursor
    let nodeStart := text.lspPosToUtf8Pos node.position
    match node.endPosition with
    | some endPos =>
      let nodeEnd := text.lspPosToUtf8Pos endPos
      nodeStart.byteIdx <= cursorPos.byteIdx && cursorPos.byteIdx < nodeEnd.byteIdx
    | none =>
      -- For nodes without end position, check if cursor is at or after start on same line
      node.position.line == cursor.line && node.position.character <= cursor.character

/-- Compute the size of a node's source range (for preferring more specific nodes). -/
private def nodeRangeSize (node : GraphNode) (text : FileMap) : Nat :=
  match node.endPosition with
  | some endPos =>
    let startOff := (text.lspPosToUtf8Pos node.position).byteIdx
    let endOff := (text.lspPosToUtf8Pos endPos).byteIdx
    endOff - startOff
  | none => 0

/-- Find the current node ID based on cursor position using range containment.
    Uses the pattern from Lean 4's `hoverableInfoAtM?`:
    1. Find all nodes whose range contains the cursor
    2. Prefer the smallest (most specific) node
    Skips nodes at position (0,0) which indicates no real position was assigned. -/
def findCurrentNodeId (nodes : Array GraphNode) (text : FileMap) (cursor : Lsp.Position) : Option Nat :=
  -- Find all nodes whose range contains cursor
  let containing := nodes.filter (nodeContainsCursor · text cursor)
  if containing.isEmpty then
    -- Fallback: find the last node whose start position is at or before cursor line
    let hasRealPosition (node : GraphNode) : Bool :=
      node.position.line != 0 || node.position.character != 0
    let best : Option (Nat × Nat) := nodes.foldl (init := none) fun best node =>
      if hasRealPosition node && node.position.line <= cursor.line then
        match best with
        | some (_, bestLine) =>
          if node.position.line >= bestLine then some (node.id, node.position.line) else best
        | none => some (node.id, node.position.line)
      else best
    best.map (·.1)
  else
    -- Prefer smallest (most specific) node
    let best := containing.foldl (init := none) fun best node =>
      let size := nodeRangeSize node text
      match best with
      | some (_, bestSize) => if size < bestSize || (size == 0 && bestSize == 0) then some (node.id, size) else best
      | none => some (node.id, size)
    best.map (·.1)

/-! ## Binder Cache -/

abbrev BinderCache := Std.HashMap FVarId Lsp.Position

/-- Build a cache of binder positions by traversing InfoTree once.
    Used for efficient goto-definition on hypotheses/bindings. -/
def buildBinderCache (infoTree : InfoTree) (text : FileMap) : BinderCache :=
  infoTree.foldInfo (init := {}) fun _ctx info cache =>
    match info with
    | .ofTermInfo { isBinder := true, expr := .fvar fvarId .., .. } =>
      info.range?.map (fun r => cache.insert fvarId (text.utf8PosToLspPos r.start)) |>.getD cache
    | _ => cache

/-- Collect terms and binder cache in a single InfoTree traversal. -/
def collectTermsAndBinders (infoTree : InfoTree) (text : FileMap)
    : Array CollectedTerm × BinderCache :=
  infoTree.foldInfo (init := (#[], {})) fun ctx info (terms, cache) =>
    match info with
    | .ofTermInfo termInfo =>
      let terms' := terms.push { ctx, termInfo, startPos := info.pos?, endPos := info.tailPos? }
      let cache' := if termInfo.isBinder then
        match termInfo.expr with
        | .fvar fvarId => info.range?.map (fun r =>
            cache.insert fvarId (text.utf8PosToLspPos r.start)) |>.getD cache
        | _ => cache
      else cache
      (terms', cache')
    | _ => (terms, cache)

/-- Collect terms, expression positions, and binder cache in a single InfoTree traversal.
    This is the most efficient method when all three are needed. -/
def collectTermsPositionsAndBinders (infoTree : InfoTree) (text : FileMap)
    : Array CollectedTerm × Array (Expr × Nat × Option Nat) × BinderCache :=
  let (terms, unsorted, cache) := infoTree.foldInfo (init := (#[], #[], {}))
    fun ctx info (terms, positions, cache) =>
      match info with
      | .ofTermInfo termInfo =>
        let terms' := terms.push { ctx, termInfo, startPos := info.pos?, endPos := info.tailPos? }
        let positions' := match info.pos? with
          | some pos =>
            let endPos := info.tailPos?.map (·.byteIdx)
            positions.push (termInfo.expr, pos.byteIdx, endPos)
          | none => positions
        let cache' := if termInfo.isBinder then
          match termInfo.expr with
          | .fvar fvarId => info.range?.map (fun r =>
              cache.insert fvarId (text.utf8PosToLspPos r.start)) |>.getD cache
          | _ => cache
        else cache
        (terms', positions', cache')
      | _ => (terms, positions, cache)
  (terms, unsorted.insertionSort fun (_, p1, _) (_, p2, _) => p1 < p2, cache)

/-! ## Per-file Context -/

/-- Per-file context needed by all DAG builders. -/
structure DagContext where
  fileMap : FileMap
  fileUri : String

/-! ## Navigation Context -/

/-- Bundled context for goto-definition navigation on bindings. -/
structure NavigationContext where
  binderCache : BinderCache := {}
  fileUri : String := ""

/-! ## Binding Formatting -/

/-- Determine the binding kind from LocalDecl. -/
def bindingKindFromDecl (decl : LocalDecl) : BindingKind :=
  match decl.binderInfo with
  | .default => if decl.value?.isSome then .letBind else .funParam
  | .implicit | .strictImplicit => .funParam
  | .instImplicit => .funParam

/-- Format a local declaration to LocalBinding for the protocol. -/
def formatLocalBinding (ppCtx : PPContext) (decl : LocalDecl)
    (nav : NavigationContext := {}) : IO LocalBinding := do
  let typeStr ← ppExprStr ppCtx decl.type
  let valueStr ← decl.value?.mapM fun v => ppExprStr ppCtx v
  let navLoc := nav.binderCache.get? decl.fvarId |>.map fun pos =>
    { definition := some { uri := nav.fileUri, position := pos } : PreresolvedNavigationTargets }
  return {
    name := decl.userName.toString
    type := .plain typeStr
    value := valueStr.map RichText.plain
    id := decl.fvarId.name.toString
    bindingKind := bindingKindFromDecl decl
    isImplicit := decl.binderInfo == .implicit || decl.binderInfo == .strictImplicit
    isInstance := decl.binderInfo == .instImplicit
    navigationLocations := navLoc
  }

/-- Extract function parameters from LocalContext. -/
def extractFunctionParams (ppCtx : PPContext) (lctx : LocalContext)
    (nav : NavigationContext := {}) : IO (Array LocalBinding) :=
  lctx.foldrM (init := #[]) fun decl acc => do
    if decl.isAuxDecl || decl.isImplementationDetail then return acc
    let binding ← formatLocalBinding ppCtx decl nav
    if binding.bindingKind == .funParam then return acc.push binding else return acc

end LeanPrism.SearchExpression
