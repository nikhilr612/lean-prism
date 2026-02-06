import Lean
import LeanDag.EffectFlow.Types
import LeanDag.NameUtils

open Lean Meta
open LeanDag.EffectFlow

namespace LeanDag.EffectFlow

def isMonadBind (e : Expr) : Bool := matchConstHead e [``Bind.bind] [".bind"]
def isStateGet (e : Expr) : Bool := matchConstHead e [``StateT.get, ``MonadState.get, ``getThe] [".get"]
def isStatePut (e : Expr) : Bool := matchConstHead e [``StateT.set, ``MonadState.set, ``set] [".set", ".put"]
def isStateModify (e : Expr) : Bool := matchConstHead e [``StateT.modifyGet, ``modify, ``modifyGet] [".modify"]
def isThrow (e : Expr) : Bool := matchConstHead e [``throw, ``Except.error, ``throwThe] [".throw"]
def isCatch (e : Expr) : Bool := matchConstHead e [``tryCatch, ``MonadExcept.tryCatch, ``Except.tryCatch] [".tryCatch", ".catch"]
def isPure (e : Expr) : Bool := matchConstHead e [``Pure.pure, ``Except.ok] [".pure"]
def isIfThenElse (e : Expr) : Bool := matchConstHead e [``ite, ``dite, ``cond] [".ite", ".dite"]

def stateGetRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.stateGet
  priority := 100
  appliesTo := isStateGet
  run _ _ := return some { kind := "stateRead", stateEffect := .read, forward := "s", backward := "" }

def ppLastArg (e : Expr) (lctx : LocalContext) : MetaM String := do
  let args := (unwrapMdata e).getAppArgs
  if args.size > 0 then
    withLCtx lctx (← getLocalInstances) do
      return toString (← Meta.ppExpr args[args.size - 1]!)
  else return ""

def statePutRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.statePut
  priority := 100
  appliesTo := isStatePut
  run e lctx := do
    let valueStr ← ppLastArg e lctx
    return some { kind := "stateWrite", stateEffect := .write, forward := "()", backward := valueStr }

def stateModifyRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.stateModify
  priority := 100
  appliesTo := isStateModify
  run e lctx := do
    let fStr ← ppLastArg e lctx
    return some { kind := "stateModify", stateEffect := .modify, forward := "()", backward := fStr }

def getLastTwoArgs (e : Expr) : Option (Expr × Expr) :=
  let args := (unwrapMdata e).getAppArgs
  if args.size >= 2 then some (args[args.size - 2]!, args[args.size - 1]!) else none

def monadBindRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.bind
  priority := 90
  appliesTo := isMonadBind
  run e _ := do
    let some (ma, f) := getLastTwoArgs e | return none
    let bindingLabel := match f with
      | .lam name _ _ _ =>
        let s := name.eraseMacroScopes.toString
        if s.isUserVisible && !s.isSyntheticParamName then some s else none
      | _ => none
    let continuationLabel := bindingLabel.getD "then"
    return some { kind := "effectBind", stateEffect := .none, displayExpr := some ma,
                  children := #[(ma, "data_flow", some "expand"), (f, "continuation", some continuationLabel)] }

def throwRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.throw
  priority := 100
  appliesTo := isThrow
  run e lctx := do
    let errStr ← ppLastArg e lctx
    return some { kind := "effectThrow", stateEffect := .error, forward := errStr, backward := "" }

def catchRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.catch
  priority := 100
  appliesTo := isCatch
  run e _ := do
    let some (ma, handler) := getLastTwoArgs e | return none
    return some { kind := "effectCatch", stateEffect := .none,
                  children := #[(ma, "control_flow", some "try"), (handler, "error_propagation", some "catch")] }

def pureRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.pure
  priority := 80
  appliesTo := isPure
  run e lctx := do
    let valueStr ← ppLastArg e lctx
    return some { kind := "effectReturn", stateEffect := .none, forward := valueStr, backward := "" }

def ifThenElseRule : EffectRule where
  name := `LeanDag.EffectFlow.MonadPatterns.ifThenElse
  priority := 95
  appliesTo := isIfThenElse
  run e _ := do
    let args := (unwrapMdata e).getAppArgs
    if args.size < 3 then return none
    return some { kind := "effectBranch", stateEffect := .none,
                  children := #[(args[args.size - 2]!, "control_flow", some "then"),
                               (args[args.size - 1]!, "control_flow", some "else")] }

initialize do
  for rule in #[stateGetRule, statePutRule, stateModifyRule, monadBindRule, ifThenElseRule, throwRule, catchRule, pureRule] do
    registerRule rule

end LeanDag.EffectFlow
