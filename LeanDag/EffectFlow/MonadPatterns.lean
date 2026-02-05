import Lean
import LeanDag.EffectFlow.RuleRegistry
import LeanDag.NameUtils

/-!
# Built-in Effect Rules

This module provides built-in effect rules for common monadic patterns:
- StateM/StateT: get, set, modify
- Except/ExceptT: throw, tryCatch
- Monad: bind (>>= and do-notation)
- Pure: pure/return
-/

open Lean Meta
open LeanDag.EffectFlow

namespace LeanDag.EffectFlow

/-! ## Helper Functions -/

/-- Unwrap mdata wrappers from an expression. -/
def unwrapMdata : Expr → Expr
  | .mdata _ inner => unwrapMdata inner
  | e => e

/-- Check if expression is a monadic bind operation. -/
def isMonadBind (e : Expr) : Bool :=
  let e := unwrapMdata e
  let fn := e.getAppFn
  match fn with
  | .const name _ =>
    name == ``Bind.bind ||
    name.toString.endsWith ".bind"
  | _ => false

/-- Check if expression is a state get operation. -/
def isStateGet (e : Expr) : Bool :=
  let e := unwrapMdata e
  let fn := e.getAppFn
  match fn with
  | .const name _ =>
    name == ``StateT.get ||
    name == ``MonadState.get ||
    name == ``getThe ||
    name.toString.endsWith ".get"
  | _ => false

/-- Check if expression is a state set/put operation. -/
def isStatePut (e : Expr) : Bool :=
  let e := unwrapMdata e
  let fn := e.getAppFn
  match fn with
  | .const name _ =>
    name == ``StateT.set ||
    name == ``MonadState.set ||
    name == ``set ||
    name.toString.endsWith ".set" ||
    name.toString.endsWith ".put"
  | _ => false

/-- Check if expression is a state modify operation. -/
def isStateModify (e : Expr) : Bool :=
  let e := unwrapMdata e
  let fn := e.getAppFn
  match fn with
  | .const name _ =>
    name == ``StateT.modifyGet ||
    name == ``modify ||
    name == ``modifyGet ||
    name.toString.endsWith ".modify"
  | _ => false

/-- Check if expression is a throw/error operation. -/
def isThrow (e : Expr) : Bool :=
  let e := unwrapMdata e
  let fn := e.getAppFn
  match fn with
  | .const name _ =>
    name == ``throw ||
    name == ``Except.error ||
    name == ``throwThe ||
    name.toString.endsWith ".throw"
  | _ => false

/-- Check if expression is a catch/tryCatch operation. -/
def isCatch (e : Expr) : Bool :=
  let e := unwrapMdata e
  let fn := e.getAppFn
  match fn with
  | .const name _ =>
    name == ``tryCatch ||
    name == ``MonadExcept.tryCatch ||
    name == ``Except.tryCatch ||
    name.toString.endsWith ".tryCatch" ||
    name.toString.endsWith ".catch"
  | _ => false

/-- Check if expression is a pure/return operation. -/
def isPure (e : Expr) : Bool :=
  let e := unwrapMdata e
  let fn := e.getAppFn
  match fn with
  | .const name _ =>
    name == ``Pure.pure ||
    name == ``Except.ok ||
    name.toString.endsWith ".pure"
  | _ => false

/-- Check if expression is an if-then-else operation. -/
def isIfThenElse (e : Expr) : Bool :=
  let e := unwrapMdata e
  let fn := e.getAppFn
  match fn with
  | .const name _ =>
    name == ``ite ||
    name == ``dite ||
    name == ``cond ||
    name.toString.endsWith ".ite" ||
    name.toString.endsWith ".dite"
  | _ => false

/-! ## Built-in Rules

These rules implement Aeneas-style forward/backward decomposition:
- Forward: what the operation returns (the "pure" result)
- Backward/GivenBack: what's returned when the effect ends (state updates, etc.)

Reference: Aeneas paper (ICFP 2022) - "Rust Verification by Functional Translation"
-/

/-- Rule for state get operations: `get` / `StateT.get`

    Aeneas semantics:
    - Forward: returns the current state s
    - Backward: identity (read-only, nothing given back)
-/
def stateGetRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.stateGet
  priority := 100
  appliesTo := isStateGet
  analyze _ _ := do
    return some {
      kind := "stateRead"
      stateEffect := .read
      forwardDesc := "λs. (s, s)"  -- Returns state, state unchanged
      backwardDesc := "identity"   -- No value given back (read-only)
    }

/-- Rule for state set operations: `set v` / `StateT.set v`

    Aeneas semantics:
    - Forward: returns () (unit)
    - Backward: returns the new state value v (what's "given back")
-/
def statePutRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.statePut
  priority := 100
  appliesTo := isStatePut
  analyze e _ := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    -- The value being set is the last argument
    let valueExpr := if args.size > 0 then some args[args.size - 1]! else none
    return some {
      kind := "stateWrite"
      stateEffect := .write
      forwardOutput := none        -- Returns () - unit
      givenBack := valueExpr       -- The new state value
      forwardDesc := "λs. ((), v)" -- Returns unit, new state is v
      backwardDesc := "v"          -- Given back value is the new state
    }

/-- Rule for state modify operations: `modify f`

    Aeneas semantics:
    - Forward: returns () (unit)
    - Backward: returns f (the modifier function that transforms state)
-/
def stateModifyRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.stateModify
  priority := 100
  appliesTo := isStateModify
  analyze e _ := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    -- The modifier function is the last argument
    let fExpr := if args.size > 0 then some args[args.size - 1]! else none
    return some {
      kind := "stateModify"
      stateEffect := .modify
      forwardOutput := none        -- Returns () - unit
      givenBack := fExpr           -- The modifier function
      forwardDesc := "λs. ((), f s)" -- Returns unit, applies f to state
      backwardDesc := "f"          -- The modifier function
    }

/-- Rule for monadic bind: `ma >>= f` or `do x ← ma; ...`

    Aeneas semantics:
    - Forward: sequences forward functions
    - Backward: composes backward functions in reverse order
-/
def monadBindRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.bind
  priority := 90
  appliesTo := isMonadBind
  analyze e _ := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    -- Bind typically has args: [monad type args..., ma, f]
    -- We need at least 2 args for ma and f
    if args.size < 2 then return none

    let ma := args[args.size - 2]!
    let f := args[args.size - 1]!

    -- Try to extract binding name from lambda, filtering out hygienic names
    let bindingLabel := match f with
      | .lam name _ _ _ =>
        let s := name.eraseMacroScopes.toString
        if s.isUserVisible && !s.isSyntheticParamName then some s else none
      | _ => none

    -- For bind `let x ← ma; ...`:
    -- Display just ma (e.g., "increment"), not the whole bind expression
    -- Forward: what ma produces (the value bound to x)
    -- Backward: would require analyzing inside ma - not available for opaque calls

    return some {
      kind := "effectBind"
      stateEffect := .none  -- Bind itself doesn't have a direct state effect
      children := #[
        (ma, "data_flow", none),
        (f, "continuation", bindingLabel)  -- Use continuation edge for the "what happens next"
      ]
      displayExpr := some ma  -- Show just ma, not the whole bind
      forwardOutput := some ma  -- Forward: what ma produces
      givenBack := none  -- Can't compute without analyzing inside ma
      forwardDesc := ""
      backwardDesc := ""
    }

/-- Rule for throw/error: `throw e`

    Aeneas semantics:
    - Forward: returns Err e (error case)
    - Backward: ⊥ (bottom - unreachable, no value given back on error path)
-/
def throwRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.throw
  priority := 100
  appliesTo := isThrow
  analyze e _ := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    -- The error value is the last argument
    let errExpr := if args.size > 0 then some args[args.size - 1]! else none
    return some {
      kind := "effectThrow"
      stateEffect := .error
      forwardOutput := errExpr     -- The error value
      givenBack := none            -- No value given back (error diverges)
      forwardDesc := "λs. Err e"   -- Returns error
      backwardDesc := "⊥"          -- Bottom - unreachable
    }

/-- Rule for catch/tryCatch: `tryCatch ma handler`

    Aeneas semantics:
    - Forward: tries ma, on error applies handler
    - Backward: combines backward functions based on execution path
-/
def catchRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.catch
  priority := 100
  appliesTo := isCatch
  analyze e _ := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    -- tryCatch typically has args: [type args..., ma, handler]
    if args.size < 2 then return none

    let ma := args[args.size - 2]!
    let handler := args[args.size - 1]!

    return some {
      kind := "effectCatch"
      stateEffect := .none  -- Catch itself doesn't have a direct state effect
      children := #[
        (ma, "control_flow", some "try"),
        (handler, "error_propagation", some "catch")
      ]
      forwardDesc := "match fwd_ma with Ok x => x | Err e => fwd_h e"
      backwardDesc := "match path with Ok => bwd_ma | Err => bwd_h"
    }

/-- Rule for pure/return: `pure a`

    Aeneas semantics:
    - Forward: returns the value a wrapped in Ok
    - Backward: identity (pure has no effects to undo)
-/
def pureRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.pure
  priority := 80  -- Lower priority so bind matches first
  appliesTo := isPure
  analyze e _ := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    -- The value being returned is the last argument
    let valueExpr := if args.size > 0 then some args[args.size - 1]! else none
    return some {
      kind := "effectReturn"
      stateEffect := .none
      forwardOutput := valueExpr   -- The pure value
      givenBack := none            -- No effect to undo
      forwardDesc := "λs. (Ok v, s)" -- Returns value, state unchanged
      backwardDesc := "identity"   -- No effect
    }

/-- Rule for if-then-else: `if cond then thenBranch else elseBranch`

    Creates control flow edges to both branches so they get analyzed.
-/
def ifThenElseRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.ifThenElse
  priority := 95  -- Higher than bind (90) but lower than state ops (100)
  appliesTo := isIfThenElse
  analyze e _ := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    -- ite/dite args: [α, (Decidable), cond, thenBranch, elseBranch]
    -- or for dite: [α, cond, thenBranch, elseBranch] with different structure
    if args.size < 3 then return none

    -- Find the then and else branches (last two args)
    let thenBranch := args[args.size - 2]!
    let elseBranch := args[args.size - 1]!

    return some {
      kind := "effectBranch"
      stateEffect := .none
      children := #[
        (thenBranch, "control_flow", some "then"),
        (elseBranch, "control_flow", some "else")
      ]
      forwardDesc := "if cond then ... else ..."
      backwardDesc := ""
    }

/-! ## Rule Registration -/

/-- Register all built-in effect rules at module load time. -/
initialize do
  for rule in #[stateGetRule, statePutRule, stateModifyRule, monadBindRule, ifThenElseRule, throwRule, catchRule, pureRule] do
    registerRule rule

end LeanDag.EffectFlow
