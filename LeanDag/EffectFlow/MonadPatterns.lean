import Lean
import LeanDag.EffectFlow.Types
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

/-! ## Helper Functions

These predicates use `matchConstHead` from LeanDag.Rule (re-exported via Types).
-/

/-- Check if expression is a monadic bind operation. -/
def isMonadBind (e : Expr) : Bool :=
  matchConstHead e [``Bind.bind] [".bind"]

/-- Check if expression is a state get operation. -/
def isStateGet (e : Expr) : Bool :=
  matchConstHead e [``StateT.get, ``MonadState.get, ``getThe] [".get"]

/-- Check if expression is a state set/put operation. -/
def isStatePut (e : Expr) : Bool :=
  matchConstHead e [``StateT.set, ``MonadState.set, ``set] [".set", ".put"]

/-- Check if expression is a state modify operation. -/
def isStateModify (e : Expr) : Bool :=
  matchConstHead e [``StateT.modifyGet, ``modify, ``modifyGet] [".modify"]

/-- Check if expression is a throw/error operation. -/
def isThrow (e : Expr) : Bool :=
  matchConstHead e [``throw, ``Except.error, ``throwThe] [".throw"]

/-- Check if expression is a catch/tryCatch operation. -/
def isCatch (e : Expr) : Bool :=
  matchConstHead e [``tryCatch, ``MonadExcept.tryCatch, ``Except.tryCatch] [".tryCatch", ".catch"]

/-- Check if expression is a pure/return operation. -/
def isPure (e : Expr) : Bool :=
  matchConstHead e [``Pure.pure, ``Except.ok] [".pure"]

/-- Check if expression is an if-then-else operation. -/
def isIfThenElse (e : Expr) : Bool :=
  matchConstHead e [``ite, ``dite, ``cond] [".ite", ".dite"]

/-! ## Built-in Rules

These rules implement return/effect decomposition for monadic operations:
- Return: what the operation produces as its result
- Effect (GivenBack): what state changes are given back to the environment
-/

/-- Rule for state get operations: `get` / `StateT.get`

    - Forward: the current state s
    - Backward: (read-only, no state change)
-/
def stateGetRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.stateGet
  priority := 100
  appliesTo := isStateGet
  run _ _ := do
    return some {
      kind := "stateRead"
      stateEffect := .read
      forward := "s"
      backward := ""
    }

/-- Rule for state set operations: `set v` / `StateT.set v`

    - Forward: () (unit)
    - Backward: the new state value v
-/
def statePutRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.statePut
  priority := 100
  appliesTo := isStatePut
  run e lctx := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    let valueStr ← if args.size > 0 then
      let valueExpr := args[args.size - 1]!
      withLCtx lctx (← getLocalInstances) do
        pure (toString (← Meta.ppExpr valueExpr))
    else pure ""
    return some {
      kind := "stateWrite"
      stateEffect := .write
      forward := "()"
      backward := valueStr
    }

/-- Rule for state modify operations: `modify f`

    - Forward: () (unit)
    - Backward: f (the modifier function that transforms state)
-/
def stateModifyRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.stateModify
  priority := 100
  appliesTo := isStateModify
  run e lctx := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    let fStr ← if args.size > 0 then
      let fExpr := args[args.size - 1]!
      withLCtx lctx (← getLocalInstances) do
        pure (toString (← Meta.ppExpr fExpr))
    else pure ""
    return some {
      kind := "stateModify"
      stateEffect := .modify
      forward := "()"
      backward := fStr
    }

/-- Rule for monadic bind: `ma >>= f` or `do x ← ma; ...`

    - Forward: sequences the return values of sub-operations
    - Backward: composes state effects in reverse order
-/
def monadBindRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.bind
  priority := 90
  appliesTo := isMonadBind
  run e _ := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    if args.size < 2 then return none

    let ma := args[args.size - 2]!
    let f := args[args.size - 1]!

    -- Try to extract binding name from lambda, filtering out hygienic names
    let bindingLabel := match f with
      | .lam name _ _ _ =>
        let s := name.eraseMacroScopes.toString
        if s.isUserVisible && !s.isSyntheticParamName then some s else none
      | _ => none

    return some {
      kind := "effectBind"
      stateEffect := .none
      children := #[
        (ma, "data_flow", none),
        (f, "continuation", bindingLabel)
      ]
      displayExpr := some ma
      forward := ""
      backward := ""
    }

/-- Rule for throw/error: `throw e`

    - Forward: the error value e
    - Backward: (error path, no state change)
-/
def throwRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.throw
  priority := 100
  appliesTo := isThrow
  run e lctx := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    let errStr ← if args.size > 0 then
      let errExpr := args[args.size - 1]!
      withLCtx lctx (← getLocalInstances) do
        pure (toString (← Meta.ppExpr errExpr))
    else pure ""
    return some {
      kind := "effectThrow"
      stateEffect := .error
      forward := errStr
      backward := ""
    }

/-- Rule for catch/tryCatch: `tryCatch ma handler`

    - Forward: tries ma, on error applies handler
    - Backward: combines state effects based on execution path
-/
def catchRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.catch
  priority := 100
  appliesTo := isCatch
  run e _ := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    if args.size < 2 then return none

    let ma := args[args.size - 2]!
    let handler := args[args.size - 1]!

    return some {
      kind := "effectCatch"
      stateEffect := .none
      children := #[
        (ma, "control_flow", some "try"),
        (handler, "error_propagation", some "catch")
      ]
      forward := ""
      backward := ""
    }

/-- Rule for pure/return: `pure a`

    - Forward: the value a
    - Backward: (pure, no state change)
-/
def pureRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.pure
  priority := 80  -- Lower priority so bind matches first
  appliesTo := isPure
  run e lctx := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    let valueStr ← if args.size > 0 then
      let valueExpr := args[args.size - 1]!
      withLCtx lctx (← getLocalInstances) do
        pure (toString (← Meta.ppExpr valueExpr))
    else pure ""
    return some {
      kind := "effectReturn"
      stateEffect := .none
      forward := valueStr
      backward := ""
    }

/-- Rule for if-then-else: `if cond then thenBranch else elseBranch`

    Creates control flow edges to both branches so they get analyzed.
-/
def ifThenElseRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.ifThenElse
  priority := 95  -- Higher than bind (90) but lower than state ops (100)
  appliesTo := isIfThenElse
  run e _ := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    if args.size < 3 then return none
    let thenBranch := args[args.size - 2]!
    let elseBranch := args[args.size - 1]!

    return some {
      kind := "effectBranch"
      stateEffect := .none
      children := #[
        (thenBranch, "control_flow", some "then"),
        (elseBranch, "control_flow", some "else")
      ]
      forward := ""
      backward := ""
    }

/-! ## Rule Registration -/

/-- Register all built-in effect rules at module load time. -/
initialize do
  for rule in #[stateGetRule, statePutRule, stateModifyRule, monadBindRule, ifThenElseRule, throwRule, catchRule, pureRule] do
    registerRule rule

end LeanDag.EffectFlow
