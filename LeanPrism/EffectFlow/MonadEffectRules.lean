import Lean
import LeanPrism.EffectFlow.EffectNodeTypes
import LeanPrism.NameUtils
import LeanPrism.DataFlow.TermPatterns

open Lean Meta
open LeanPrism.EffectFlow
open LeanPrism.DataFlow.TermPatterns (matchShape? getIfThenElseSyntaxParts isMatchExpr findMatchSyntax getMatchAltPatternStx getMatchAltRhsStx getMatchScrutineeSyntax syntaxSourceText)

namespace LeanPrism.EffectFlow

def doSeqItems (doSeq : Syntax) : Option (Array Syntax) :=
  if doSeq.isOfKind ``Lean.Parser.Term.doSeqIndent then some doSeq[0].getArgs
  else if doSeq.isOfKind ``Lean.Parser.Term.doSeqBracketed then some doSeq[1].getArgs
  else none

def getDoSeqStmts (stx : Syntax) : Option (Array Syntax) :=
  if stx.isOfKind ``Lean.Parser.Term.do then doSeqItems stx[1] else doSeqItems stx

def unwrapDoSeqItem (stx : Syntax) : Syntax :=
  if stx.getKind == `Lean.Parser.Term.doSeqItem then stx[0] else stx

def getFirstDoStmt (stx : Syntax) : Option Syntax :=
  if let some stmts := getDoSeqStmts stx then
    stmts[0]?.map unwrapDoSeqItem
  else if stx.getKind == `Lean.Parser.Term.doLetArrow ||
          stx.getKind == `Lean.Parser.Term.doLet ||
          stx.getKind == `Lean.Parser.Term.doExpr then
    some stx
  else none

def getRemainingDoStmts (stx : Syntax) : Option Syntax :=
  if let some stmts := getDoSeqStmts stx then
    if stmts.size > 1 then
      let remaining := stmts.extract 1 stmts.size
      some (Syntax.node .none `Lean.Parser.Term.do
        #[Syntax.atom .none "do",
          Syntax.node .none `Lean.Parser.Term.doSeqIndent
            #[Syntax.node .none `null remaining]])
    else none
  else none

def getDoBindParts (stx : Syntax) : Option (Syntax × Option Syntax) :=
  let stmt? := getFirstDoStmt stx
  match stmt? with
  | some stmt =>
    if stmt.getKind == `Lean.Parser.Term.doLetArrow then
      let doIdDecl := stmt[2]
      let doExprStx := doIdDecl[3]
      let valueStx := if doExprStx.getKind == `Lean.Parser.Term.doExpr then doExprStx[0] else doExprStx
      some (valueStx, getRemainingDoStmts stx)
    else if stmt.getKind == `Lean.Parser.Term.doLet then
      some (stmt, getRemainingDoStmts stx)
    else if stmt.getKind == `Lean.Parser.Term.doExpr then
      some (stmt[0], getRemainingDoStmts stx)
    else none
  | none => none

def getTryCatchParts (stx : Syntax) : Option (Syntax × Syntax) :=
  if stx.getKind == `Lean.Parser.Term.doTry then
    let tryBody := stx[1]
    let catchClauses := stx[2]
    if catchClauses.getNumArgs >= 1 then
      some (tryBody, catchClauses[0])
    else none
  else none

def isMonadBind (e : Expr) : Bool :=
  matchConstHead e [``Bind.bind, ``StateT.bind, ``ExceptT.bind, ``ReaderT.bind, ``OptionT.bind, ``EStateM.bind]
def isStateGet (e : Expr) : Bool :=
  matchConstHead e [``MonadState.get, ``MonadStateOf.get, ``getThe, ``StateT.get, ``EStateM.get]
def isStatePut (e : Expr) : Bool :=
  matchConstHead e [``MonadState.set, ``MonadStateOf.set, ``StateT.set, ``EStateM.set]
def isStateModify (e : Expr) : Bool :=
  matchConstHead e [``modify, ``modifyThe, ``modifyGet, ``modifyGetThe, ``MonadState.modifyGet,
    ``MonadStateOf.modifyGet, ``StateT.modifyGet, ``EStateM.modifyGet]
def isThrow (e : Expr) : Bool :=
  matchConstHead e [``MonadExcept.throw, ``MonadExceptOf.throw, ``throwThe, ``Except.error]
def isCatch (e : Expr) : Bool :=
  matchConstHead e [``MonadExcept.tryCatch, ``MonadExceptOf.tryCatch, ``tryCatchThe, ``Except.tryCatch,
    ``ExceptT.tryCatch, ``EStateM.tryCatch]
def isPure (e : Expr) : Bool := matchConstHead e [``Pure.pure, ``Except.ok]
def isIfThenElse (e : Expr) : Bool := matchConstHead e [``ite, ``dite, ``cond]

def isMonadicExpr (e : Expr) : Bool :=
  isMonadBind e || isStateGet e || isStatePut e || isStateModify e || isThrow e || isCatch e

def stateGetRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.stateGet
  priority := 100
  appliesTo := isStateGet
  run _ _ _ := return some { kind := "stateRead" }

def getLastArg (e : Expr) : Option Expr :=
  e.consumeMData.getAppArgs.back?

def statePutRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.statePut
  priority := 100
  appliesTo := isStatePut
  run e _ _ := return some { kind := "stateWrite", backwardExpr := getLastArg e }

def stateModifyRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.stateModify
  priority := 100
  appliesTo := isStateModify
  run e _ _ := return some { kind := "stateModify", backwardExpr := getLastArg e }

def getLastTwoArgs (e : Expr) : Option (Expr × Expr) :=
  let args := e.consumeMData.getAppArgs
  if h : args.size >= 2 then
    some (args[args.size - 2], args[args.size - 1])
  else none

def monadBindRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.bind
  priority := 90
  appliesTo := isMonadBind
  run e _ stx? := do
    let some (ma, f) := getLastTwoArgs e | return none
    let boundName := match f.consumeMData with
      | .lam name _ _ _ => Name.toDisplayStringOpt name
      | _ => none
    let stmtStx := stx?.bind getFirstDoStmt
    let (maStx, fStx) := match stx?.bind getDoBindParts with
      | some (v, rest) => (some v, rest)
      | none => (stx?, stx?)
    return some { kind := "effectBind", displayExpr := some ma,
                  nodeSyntax := stmtStx,
                  forward := boundName,
                  children := #[⟨ma, "data_flow", some "expand", maStx⟩, ⟨f, "continuation", some "then", fStx⟩] }

def throwRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.throw
  priority := 100
  appliesTo := isThrow
  run e _ _ := return some { kind := "effectThrow", backwardExpr := getLastArg e }

def catchRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.catch
  priority := 100
  appliesTo := isCatch
  run e _ stx? := do
    let some (ma, handler) := getLastTwoArgs e | return none
    let (tryStx, catchStx) := match stx?.bind getTryCatchParts with
      | some (t, c) => (some t, some c)
      | none => (none, none)
    return some { kind := "effectCatch",
                  children := #[⟨ma, "control_flow", some "try", tryStx⟩, ⟨handler, "error_propagation", some "catch", catchStx⟩] }

def pureRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.pure
  priority := 80
  appliesTo := isPure
  run e _ _ := return some { kind := "effectReturn", forwardExpr := getLastArg e }

def ifThenElseRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.ifThenElse
  priority := 95
  appliesTo := isIfThenElse
  run e _ stx? := do
    let args := e.consumeMData.getAppArgs
    if h : args.size >= 5 then
      let cond := args[1]
      let thenBr := args[3]
      let elseBr := args[4]
      let ifStx? := stx?.map fun stx => (getFirstDoStmt stx).getD stx
      let (thenStx, elseStx) := match ifStx?.bind getIfThenElseSyntaxParts with
        | some (_, t, el) => (some t, some el)
        | none => (none, none)
      return some { kind := "effectBranch",
                    displayExpr := some cond,
                    children := #[⟨thenBr, "control_flow", some "then", thenStx⟩,
                                 ⟨elseBr, "control_flow", some "else", elseStx⟩] }
    else return none

def matchArmsRule : EffectRule where
  name := `LeanPrism.EffectFlow.MonadPatterns.matchArms
  priority := 95
  appliesTo := isMatchExpr
  run e _ stx? := do
    let some shape ← matchShape? e | return none
    let some firstDiscriminant := shape.discriminants[0]? | return none
    let matchStx? := stx?.bind findMatchSyntax
    let armLabel (armIdx : Nat) : String :=
      (matchStx?.bind (getMatchAltPatternStx · armIdx) |>.bind syntaxSourceText).getD s!"arm {armIdx + 1}"
    let arms := shape.arms.mapIdx fun armIdx arm =>
      ⟨arm, "control_flow", some (armLabel armIdx), matchStx?.bind (getMatchAltRhsStx · armIdx)⟩
    return some { kind := "effectBranch",
                  displayExpr := some firstDiscriminant,
                  nodeSyntax := matchStx?.bind getMatchScrutineeSyntax,
                  children := arms }

initialize do
  for rule in #[stateGetRule, statePutRule, stateModifyRule, monadBindRule, ifThenElseRule, matchArmsRule, throwRule, catchRule, pureRule] do
    registerRule rule

end LeanPrism.EffectFlow
