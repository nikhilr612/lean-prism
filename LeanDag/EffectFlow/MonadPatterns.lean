import Lean
import LeanDag.EffectFlow.RuleRegistry
import LeanDag.Graph

/-!
# Built-in Effect Rules

This module provides built-in effect rules for common monadic patterns:
- StateM/StateT: get, set, modify
- Except/ExceptT: throw, tryCatch
- Monad: bind (>>= and do-notation)
- Pure: pure/return
-/

open Lean Meta
open LeanDag.Graph.EffectKind
open LeanDag.Graph.EdgeKind

namespace LeanDag.EffectFlow.MonadPatterns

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

/-! ## Built-in Rules -/

/-- Rule for state get operations: `get` / `StateT.get` -/
def stateGetRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.stateGet
  priority := 100
  appliesTo := isStateGet
  analyze _ _ := do
    return some {
      kind := stateRead
      forward := "λs. (s, s)"
      backward := "λs. s"
    }

/-- Rule for state set operations: `set v` / `StateT.set v` -/
def statePutRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.statePut
  priority := 100
  appliesTo := isStatePut
  analyze e _ := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    -- Try to get the value being set
    let valueStr := if args.size > 0 then
      -- Last argument is typically the value
      let value := args[args.size - 1]!
      s!"{value}"  -- Will be pretty-printed later
    else "v"
    return some {
      kind := stateWrite
      forward := s!"λs. ((), {valueStr})"
      backward := valueStr
    }

/-- Rule for state modify operations: `modify f` -/
def stateModifyRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.stateModify
  priority := 100
  appliesTo := isStateModify
  analyze e _ := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    let fStr := if args.size > 0 then s!"{args[args.size - 1]!}" else "f"
    return some {
      kind := stateModify
      forward := s!"λs. ((), {fStr} s)"
      backward := s!"{fStr}"
    }

/-- Rule for monadic bind: `ma >>= f` or `do x ← ma; ...` -/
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

    -- Try to extract binding name from lambda
    let bindingLabel := match f with
      | .lam name _ _ _ => some name.toString
      | _ => none

    return some {
      kind := effectBind
      children := #[
        (ma, dataFlow, none),
        (f, dataFlow, bindingLabel)
      ]
      forward := "sequence"
      backward := "compose"
    }

/-- Rule for throw/error: `throw e` -/
def throwRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.throw
  priority := 100
  appliesTo := isThrow
  analyze e _ := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    let errStr := if args.size > 0 then s!"{args[args.size - 1]!}" else "err"
    return some {
      kind := effectThrow
      forward := s!"λ_. Err {errStr}"
      backward := "⊥"
    }

/-- Rule for catch/tryCatch: `tryCatch ma handler` -/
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
      kind := effectCatch
      children := #[
        (ma, controlFlow, some "try"),
        (handler, errorPropagation, some "catch")
      ]
      forward := "tryCatch"
      backward := "handleErr"
    }

/-- Rule for pure/return: `pure a` -/
def pureRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.pure
  priority := 80  -- Lower priority so bind matches first
  appliesTo := isPure
  analyze e _ := do
    let e := unwrapMdata e
    let args := e.getAppArgs
    let valueStr := if args.size > 0 then s!"{args[args.size - 1]!}" else "a"
    return some {
      kind := effectReturn
      forward := s!"λs. (Ok {valueStr}, s)"
      backward := "id"
    }

/-! ## Rule Registration -/

/-- Register all built-in effect rules at module load time. -/
initialize do
  for rule in #[stateGetRule, statePutRule, stateModifyRule, monadBindRule, throwRule, catchRule, pureRule] do
    registerRule rule

end LeanDag.EffectFlow.MonadPatterns
