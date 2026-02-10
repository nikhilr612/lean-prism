import Lean
import LeanPrism.EffectFlow.EffectNodeTypes
import LeanPrism.NameUtils

open Lean Meta
open LeanPrism.EffectFlow

namespace LeanPrism.EffectFlow

def isMonadBind (e : Expr) : Bool := matchConstHead e [``Bind.bind] [".bind"]
def isStateGet (e : Expr) : Bool := matchConstHead e [``StateT.get, ``MonadState.get, ``getThe] [".get"]
def isStatePut (e : Expr) : Bool := matchConstHead e [``StateT.set, ``MonadState.set, ``set] [".set", ".put"]
def isStateModify (e : Expr) : Bool := matchConstHead e [``StateT.modifyGet, ``modify, ``modifyGet] [".modify"]
def isThrow (e : Expr) : Bool := matchConstHead e [``throw, ``Except.error, ``throwThe] [".throw"]
def isCatch (e : Expr) : Bool := matchConstHead e [``tryCatch, ``MonadExcept.tryCatch, ``Except.tryCatch] [".tryCatch", ".catch"]
def isPure (e : Expr) : Bool := matchConstHead e [``Pure.pure, ``Except.ok] [".pure"]
def isIfThenElse (e : Expr) : Bool := matchConstHead e [``ite, ``dite, ``cond] [".ite", ".dite"]

def isMonadicExpr (e : Expr) : Bool :=
  isMonadBind e || isStateGet e || isStatePut e || isStateModify e || isThrow e || isCatch e

def stateGetRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.stateGet
  priority := 100
  appliesTo := isStateGet
  run _ _ _ := return some { kind := "stateRead", forward := some "s" }

def ppLastArg (e : Expr) (lctx : LocalContext) : MetaM (Option String) := do
  let args := e.consumeMData.getAppArgs
  match args.back? with
  | some last =>
    withLCtx lctx (← getLocalInstances) do
      return some (toString (← Meta.ppExpr last))
  | none => return none

def statePutRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.statePut
  priority := 100
  appliesTo := isStatePut
  run e lctx _ := do
    let valueStr ← ppLastArg e lctx
    return some { kind := "stateWrite", forward := some "()", backward := valueStr }

def stateModifyRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.stateModify
  priority := 100
  appliesTo := isStateModify
  run e lctx _ := do
    let fStr ← ppLastArg e lctx
    return some { kind := "stateModify", forward := some "()", backward := fStr }

def getLastTwoArgs (e : Expr) : Option (Expr × Expr) :=
  let args := e.consumeMData.getAppArgs
  if h : args.size >= 2 then
    some (args[args.size - 2], args[args.size - 1])
  else none

def monadBindRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.bind
  priority := 90
  appliesTo := isMonadBind
  run e _ _ := do
    let some (ma, f) := getLastTwoArgs e | return none
    let boundName := match f.consumeMData with
      | .lam name _ _ _ => Name.toDisplayStringOpt name
      | _ => none
    return some { kind := "effectBind", displayExpr := some ma,
                  forward := boundName,
                  children := #[⟨ma, "data_flow", some "expand"⟩, ⟨f, "continuation", some "then"⟩] }

def throwRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.throw
  priority := 100
  appliesTo := isThrow
  run e lctx _ := do
    let errStr ← ppLastArg e lctx
    return some { kind := "effectThrow", backward := errStr }

def catchRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.catch
  priority := 100
  appliesTo := isCatch
  run e _ _ := do
    let some (ma, handler) := getLastTwoArgs e | return none
    return some { kind := "effectCatch",
                  children := #[⟨ma, "control_flow", some "try"⟩, ⟨handler, "error_propagation", some "catch"⟩] }

def pureRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.pure
  priority := 80
  appliesTo := isPure
  run e lctx _ := do
    let valueStr ← ppLastArg e lctx
    return some { kind := "effectReturn", forward := valueStr }

def ifThenElseRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.ifThenElse
  priority := 95
  appliesTo := isIfThenElse
  run e _ _ := do
    let args := e.consumeMData.getAppArgs
    if h : args.size >= 5 then
      let cond := args[1]
      let thenBr := args[3]
      let elseBr := args[4]
      return some { kind := "effectBranch",
                    displayExpr := some cond,
                    children := #[⟨thenBr, "control_flow", some "then"⟩,
                                 ⟨elseBr, "control_flow", some "else"⟩] }
    else return none

initialize do
  for rule in #[stateGetRule, statePutRule, stateModifyRule, monadBindRule, ifThenElseRule, throwRule, catchRule, pureRule] do
    registerRule rule

end LeanPrism.EffectFlow
