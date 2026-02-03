import Lean
import Std.Data.HashMap
import LeanDag.EffectFlow.RuleRegistry
import LeanDag.Logging
import LeanDag.EffectFlow.MonadPatterns

/-!
# Effect Flow Expression Traversal

This module provides the main traversal function that analyzes expressions
for monadic effects using registered rules. The traversal:

1. Finds the highest-priority matching rule for an expression
2. Applies the rule to get effect analysis results
3. Recursively processes children
4. Builds a flat array of analyzed nodes
-/

open Lean Meta

namespace LeanDag.EffectFlow

/-! ## Traversal State -/

/-- A node produced during traversal. -/
structure EffectNode where
  /-- Unique node ID -/
  id : Nat
  /-- The expression at this node (full expression for identification) -/
  expr : Expr
  /-- Expression to display as node content (may differ from expr for bind nodes) -/
  displayExpr : Expr
  /-- Local context for pretty-printing this expression -/
  lctx : LocalContext
  /-- Node kind (e.g., "stateRead", "effectBind") -/
  kind : String
  /-- Forward output - pretty-printed string of what the operation returns -/
  forwardOutput : String := ""
  /-- Given back - pretty-printed string of what's returned when effect ends -/
  givenBack : String := ""
  /-- State effect type as string -/
  stateEffect : String := "none"
  /-- Symbolic forward description (when no concrete expr) -/
  forwardDesc : String := ""
  /-- Symbolic backward description (when no concrete expr) -/
  backwardDesc : String := ""
  /-- Source position as byte offset -/
  position : Option Nat := none
  /-- Child node IDs with edge info -/
  children : Array (Nat × String × Option String) := #[]  -- (childId, edgeKind, edgeLabel)
  /-- Parent node ID -/
  parent : Option Nat := none
  /-- Depth in tree -/
  depth : Nat := 0
  /-- Additional metadata -/
  extraMetadata : List (String × String) := []
  deriving Inhabited

/-- State maintained during traversal. -/
structure TraverseState where
  /-- All nodes collected so far -/
  nodes : Array EffectNode := #[]
  /-- Next node ID to assign -/
  nextId : Nat := 0
  /-- Current depth in the tree -/
  depth : Nat := 0
  /-- Maximum recursion depth -/
  maxDepth : Nat := 100
  /-- All (expr, position) pairs sorted by position, for sequential claiming -/
  allPositions : Array (Expr × Nat) := #[]
  /-- Set of positions that have already been assigned to nodes -/
  claimedPositions : Std.HashSet Nat := {}
  deriving Inhabited

/-- Monad for traversal with state. -/
abbrev TraverseM := StateT TraverseState MetaM

/-! ## Main Traversal -/

/-- Analyze an expression for effects using registered rules.

Returns the node ID of the created node (if any).
-/
partial def analyzeExpr (e : Expr) (lctx : LocalContext) (parentId : Option Nat := none)
    : TraverseM (Option Nat) := do
  let state ← get

  -- Check depth limit
  if state.depth >= state.maxDepth then
    return none

  -- Find matching rule from registry
  let rule? ← findRule e

  match rule? with
  | some rule =>
    match ← rule.analyze e lctx with
    | some result =>
      -- Create node
      let nodeId := state.nextId
      modify fun s => { s with nextId := s.nextId + 1 }

      -- Process children
      let mut childInfos : Array (Nat × String × Option String) := #[]
      modify fun s => { s with depth := s.depth + 1 }

      for (childExpr, edgeKind, edgeLabel) in result.children do
        let childId? ← analyzeExpr childExpr lctx (some nodeId)
        if let some childId := childId? then
          childInfos := childInfos.push (childId, edgeKind, edgeLabel)

      modify fun s => { s with depth := s.depth - 1 }

      -- Pretty-print forward/backward expressions with proper local context
      let forwardOutputStr ← match result.forwardOutput with
        | some fwdExpr => do
          withLCtx lctx (← getLocalInstances) do
            pure (toString (← Meta.ppExpr fwdExpr))
        | none => pure ""
      let givenBackStr ← match result.givenBack with
        | some bwdExpr => do
          withLCtx lctx (← getLocalInstances) do
            pure (toString (← Meta.ppExpr bwdExpr))
        | none => pure ""

      -- Look up position for displayExpr (the expression we show to user)
      -- Find the first unclaimed position that matches the expression
      let state' ← get
      let displayExpr := result.displayExpr.getD e

      -- DEBUG: Log what we're trying to match
      let displayStr := toString displayExpr
      let eStr := toString e
      let displayFn := displayExpr.getAppFn
      let eFn := e.getAppFn
      let displayFnName := match displayFn with | .const n _ => some n.toString | _ => none
      let eFnName := match eFn with | .const n _ => some n.toString | _ => none

      -- Find matching position that hasn't been claimed yet
      -- Try displayExpr first, then fall back to full expression e
      let position := state'.allPositions.findSome? (fun (expr, byteOffset) =>
        if !state'.claimedPositions.contains byteOffset &&
           (Expr.equal displayExpr expr || Expr.equal e expr) then
          some byteOffset
        else none)

      -- Log result
      if position.isNone then
        LeanDag.logToFile s!"[EffectFlow] Node {nodeId} ({result.kind}) NO MATCH: displayFn={displayFnName}, eFn={eFnName}"
        LeanDag.logToFile s!"[EffectFlow]   displayExpr (first 80): {displayStr.take 80}"

      -- Claim this position so other nodes don't reuse it
      if let some pos := position then
        modify fun s => { s with claimedPositions := s.claimedPositions.insert pos }

      let node : EffectNode := {
        id := nodeId
        expr := e
        displayExpr := displayExpr
        lctx := lctx
        kind := result.kind
        forwardOutput := forwardOutputStr
        givenBack := givenBackStr
        stateEffect := result.stateEffect.toString
        forwardDesc := result.forwardDesc
        backwardDesc := result.backwardDesc
        position := position
        children := childInfos
        parent := parentId
        depth := state.depth
        extraMetadata := result.extraMetadata
      }
      modify fun s => { s with nodes := s.nodes.push node }

      return some nodeId

    | none =>
      -- Rule matched but analyze returned none - try default recursion
      defaultRecurse e lctx parentId

  | none =>
    -- No rule matched - try default recursion
    defaultRecurse e lctx parentId

where
  /-- Try to unfold a constant and analyze its definition body (shallow, depth=1). -/
  tryUnfoldAndAnalyze (e : Expr) (lctx : LocalContext) (parentId : Option Nat)
      : TraverseM (Option Nat) := do
    let state ← get
    -- Only unfold at depth 0 (top level of a function call) to keep it shallow
    if state.depth > 1 then return none
    -- Get the head constant and arguments
    let headFn := e.getAppFn
    let args := e.getAppArgs
    -- Check if head is a constant
    let some (name, us) := headFn.constName?.map (·, headFn.constLevels!) | return none
    -- Skip internal names
    if name.isAnonymous || name.isNum || name.hasMacroScopes then return none
    -- Look up the definition
    let some constInfo := (← getEnv).find? name | return none
    match constInfo with
    | .defnInfo val =>
      -- Unfold the definition: apply universe levels and arguments
      let body := val.value.instantiateLevelParams val.levelParams us
      let body := body.beta args
      analyzeExpr body lctx parentId
    | _ => return none

  /-- Default recursion into subexpressions. -/
  defaultRecurse (e : Expr) (lctx : LocalContext) (parentId : Option Nat) : TraverseM (Option Nat) := do
    match e with
    | .app _ _ =>
      -- Try to unfold if it's a function application
      let result? ← tryUnfoldAndAnalyze e lctx parentId
      if result?.isSome then return result?
      -- Fall back to analyzing function and args separately
      let fn := e.getAppFn
      let args := e.getAppArgs
      let fnId? ← analyzeExpr fn lctx parentId
      for arg in args do
        let _ ← analyzeExpr arg lctx parentId
      return fnId?
    | .const .. =>
      -- A constant - try to unfold
      tryUnfoldAndAnalyze e lctx parentId
    | .lam name ty body bi =>
      -- Extend local context with the lambda-bound variable
      let fvarId ← mkFreshFVarId
      let lctx' := lctx.mkLocalDecl fvarId name ty bi
      modify fun s => { s with depth := s.depth + 1 }
      -- Instantiate the body with the new free variable
      let body' := body.instantiate1 (.fvar fvarId)
      let result ← analyzeExpr body' lctx' parentId
      modify fun s => { s with depth := s.depth - 1 }
      return result
    | .letE name ty value body _ =>
      let _ ← analyzeExpr value lctx parentId
      -- Extend local context with the let-bound variable
      let fvarId ← mkFreshFVarId
      let lctx' := lctx.mkLetDecl fvarId name ty value
      modify fun s => { s with depth := s.depth + 1 }
      -- Instantiate the body with the new free variable
      let body' := body.instantiate1 (.fvar fvarId)
      let result ← analyzeExpr body' lctx' parentId
      modify fun s => { s with depth := s.depth - 1 }
      return result
    | .mdata _ inner =>
      analyzeExpr inner lctx parentId
    | _ => return none

/-- Analyze an expression starting from initial state.
    Returns all effect nodes found during traversal.
    allPositions should be sorted by byte offset (source order) for correct position claiming. -/
def analyze (e : Expr) (lctx : LocalContext)
    (allPositions : Array (Expr × Nat) := #[])
    (maxDepth : Nat := 100) : MetaM (Array EffectNode) := do
  let (_, state) ← analyzeExpr e lctx |>.run { maxDepth, allPositions }
  return state.nodes

/-! ## Significant Expression Filter -/

/-- Check if an expression is "significant" for effect flow visualization.
    We want monadic operations, not internal elaboration details. -/
def isSignificantEffectExpr (e : Expr) : Bool :=
  MonadPatterns.isMonadBind e ||
  MonadPatterns.isStateGet e ||
  MonadPatterns.isStatePut e ||
  MonadPatterns.isStateModify e ||
  MonadPatterns.isThrow e ||
  MonadPatterns.isCatch e ||
  MonadPatterns.isPure e

end LeanDag.EffectFlow
