import Lean
import LeanPrism.DataFlow.Types
import LeanPrism.NameUtils

open Lean Meta

namespace LeanPrism.DataFlow.TermPatterns

def isMatchSyntax (stx : Syntax) : Bool :=
  stx.getKind == `Lean.Parser.Term.match || stx.getKind == `Lean.Parser.Term.doMatch

def syntaxSourceText (stx : Syntax) : Option String :=
  stx.getSubstring? (withLeading := false) (withTrailing := false)
    |>.map (·.toString.trimAscii.toString)

def matchAltSyntaxes (matchStx : Syntax) : Array Syntax :=
  if !isMatchSyntax matchStx then #[]
  else match matchStx.getArgs.find? (·.isOfKind ``Lean.Parser.Term.matchAlts) with
    | some matchAlts => matchAlts[0].getArgs
    | none => #[]

def getMatchAltPatternStx (matchStx : Syntax) (armIdx : Nat) : Option Syntax :=
  (matchAltSyntaxes matchStx)[armIdx]? |>.map (·[1])

partial def unwrapClear (stx : Syntax) : Syntax :=
  if stx.getKind == `Lean.Parser.Term.clear && stx.getNumArgs >= 4 then
    unwrapClear stx[3]
  else stx

partial def findMatchSyntax (stx : Syntax) : Option Syntax :=
  if isMatchSyntax stx then some stx
  else stx.getArgs.findSome? findMatchSyntax

def getMatchAltRhsStx (matchStx : Syntax) (armIdx : Nat) : Option Syntax :=
  let alts := matchAltSyntaxes matchStx
  match alts[armIdx]? with
  | some alt => some (unwrapClear alt[3])
  | none =>
    alts.findSome? fun alt =>
      let rhs := unwrapClear alt[3]
      if rhs.getKind == `termIfThenElse || rhs.getKind == `termDepIfThenElse then some rhs
      else none

def getIfThenElseSyntaxParts (stx : Syntax) : Option (Syntax × Syntax × Syntax) :=
  let kind := stx.getKind
  if kind == `termIfThenElse then
    some (stx[1], stx[3], stx[5])
  else if kind == `termDepIfThenElse then
    some (stx[3], stx[5], stx[7])
  else if kind == `Lean.Parser.Term.doIf then
    some (stx[1], stx[3], stx[5][1])
  else none

def getLetValueSyntax (stx : Syntax) : Option Syntax :=
  let kind := stx.getKind
  if kind == `Lean.Parser.Term.let || kind == `Lean.Parser.Term.«let» then
    let letDeclWrapper := stx[2]
    if letDeclWrapper.getNumArgs == 0 then none
    else
      let letDecl := letDeclWrapper[0]
      let declKind := letDecl.getKind
      if declKind == `Lean.Parser.Term.letPatDecl then
        if letDecl.getNumArgs >= 5 then some letDecl[4] else none
      else if declKind == `Lean.Parser.Term.letIdDecl then
        if letDecl.getNumArgs >= 4 then some letDecl[3] else none
      else
        if letDecl.getNumArgs >= 4 then some letDecl[3] else none
  else none

def getLetBodySyntax (stx : Syntax) : Option Syntax :=
  let kind := stx.getKind
  if kind == `Lean.Parser.Term.let || kind == `Lean.Parser.Term.«let» then
    if stx.getNumArgs >= 5 then some stx[4]
    else if stx.getNumArgs >= 4 then some stx[3]
    else none
  else none

def getMatchScrutineeSyntax (stx : Syntax) : Option Syntax :=
  if isMatchSyntax stx then
    stx.getArgs.find? fun child => child.getArgs.any (·.isOfKind ``Lean.Parser.Term.matchDiscr)
  else none

def isDestructuringLet (stx : Syntax) : Bool :=
  let kind := stx.getKind
  if kind == `Lean.Parser.Term.let || kind == `Lean.Parser.Term.«let» then
    let letDeclWrapper := stx[2]
    if letDeclWrapper.getNumArgs == 0 then false
    else letDeclWrapper[0].getKind == `Lean.Parser.Term.letPatDecl
  else false

def getLetPatternSyntax (stx : Syntax) : Option Syntax :=
  let kind := stx.getKind
  if kind == `Lean.Parser.Term.let || kind == `Lean.Parser.Term.«let» then
    let letDeclWrapper := stx[2]
    if letDeclWrapper.getNumArgs == 0 then none
    else
      let letDecl := letDeclWrapper[0]
      if letDecl.getKind == `Lean.Parser.Term.letPatDecl && letDecl.getNumArgs >= 1 then
        some letDecl[0]
      else none
  else none

def isIfThenElse (e : Expr) : Bool :=
  e.consumeMData.isIte || e.consumeMData.isDIte

def getIfThenElseBranches (e : Expr) : Option (Expr × Expr × Expr) :=
  if isIfThenElse e then some (e.consumeMData.getArg! 1, e.consumeMData.getArg! 3, e.consumeMData.getArg! 4)
  else none

def isMatchExpr (e : Expr) : Bool :=
  match (Expr.consumeMData e).getAppFn with
  | .const (.str _ s) _ => s == "casesOn" || s == "recOn" || s.startsWith "match_"
  | _ => false

def isElaborationLambda : Expr → Bool
  | .lam name _ body _ => name.toString.isSyntheticParamName && isMatchExpr (Expr.consumeMData body)
  | _ => false

partial def isNestedElaborationLambda : Expr → Bool
  | .lam name _ body _ =>
    let body' := Expr.consumeMData body
    name.toString.isSyntheticParamName && (isMatchExpr body' || isNestedElaborationLambda body')
  | _ => false

partial def unwrapElaborationLambdas : Expr → Array EnclosingBinder → Expr × Array EnclosingBinder
  | .lam name ty body _, binders =>
    let body' := Expr.consumeMData body
    if name.toString.isSyntheticParamName && (isMatchExpr body' || isNestedElaborationLambda body')
    then unwrapElaborationLambdas body' (binders.push { name, type := ty })
    else (Expr.lam name ty body .default, binders)
  | e, binders => (e, binders)

structure MatchShape where
  discriminants : Array Expr
  arms : Array Expr

def matchShape? (e : Expr) : MetaM (Option MatchShape) := do
  let some matcherApp ← matchMatcherApp? e.consumeMData (alsoCasesOn := true) | return none
  let arms := matcherApp.alts.mapIdx fun armIdx arm =>
    if matcherApp.altInfos[armIdx]?.any (·.hasUnitThunk) then arm.beta #[mkConst ``Unit.unit] else arm
  return some { discriminants := matcherApp.discrs, arms }

def isConjunction (e : Expr) : Bool :=
  match (Expr.consumeMData e).getAppFn with
  | .const name _ => name == ``And || name == ``Bool.and || name == ``and
  | _ => false

def getConjunctionParts (e : Expr) : Option (Expr × Expr) :=
  let e := Expr.consumeMData e
  let args := e.getAppArgs
  match e.getAppFn with
  | .const name _ =>
    if (name == ``And || name == ``Bool.and || name == ``and) && args.size >= 2
    then some (args[0]!, args[1]!)
    else none
  | _ => none

partial def flattenConjunction (e : Expr) : List Expr :=
  match getConjunctionParts e with
  | some (left, right) => flattenConjunction left ++ flattenConjunction right
  | none => [e]

def extractBoolCondition (cond : Expr) : Expr :=
  match cond.consumeMData.eq? with
  | some (_, lhs, _) => lhs
  | none => cond.consumeMData

def letRule : Rule where
  name := `LeanPrism.DataFlow.TermPatterns.let
  priority := 100
  appliesTo := Expr.isLet
  run e _ stx? := pure <| match e with
    | .letE name ty value body _ =>
      let valueStx := stx?.bind getLetValueSyntax
      let bodyStx := stx?.bind getLetBodySyntax
      some { nodes := #[{ kind := .binding name, expr := value, edgeStrength := 3, patternSyntax := valueStx }],
             children := some #[{ expr := body, parentNodeIdx := 0, binders := #[{ name, type := ty }], stx := bodyStx }] }
    | _ => none

def lambdaRule : Rule where
  name := `LeanPrism.DataFlow.TermPatterns.lambda
  priority := 100
  appliesTo e := e.isLambda && !isElaborationLambda e && !isNestedElaborationLambda e
  run e _ _ := pure <| match e with
    | .lam name ty body _ =>
      some { nodes := #[{ kind := .lambda name, expr := e, edgeStrength := 3 }],
             children := some #[{ expr := body, parentNodeIdx := 0, binders := #[{ name, type := ty }] }] }
    | _ => none

def ifThenElseRule : Rule where
  name := `LeanPrism.DataFlow.TermPatterns.ifThenElse
  priority := 90
  appliesTo := isIfThenElse
  run e _ stx? := do
    let some (cond, thenBr, elseBr) := getIfThenElseBranches e | return none
    let syntaxParts := stx?.bind getIfThenElseSyntaxParts
    let condStx := syntaxParts.map (·.1)
    let thenStx := syntaxParts.map (·.2.1)
    let elseStx := syntaxParts.map (·.2.2)
    let condParts := flattenConjunction (extractBoolCondition cond)
    let condNodes : Array RuleNode := condParts.toArray.mapIdx fun i part =>
      { kind := .conditionPart i, expr := part,
        parentIndex := if i == 0 then none else some (i - 1), edgeStrength := 2,
        patternSyntax := if i == 0 then condStx else none }
    let branchParentIdx := condNodes.size - 1
    let thenNode : RuleNode := { kind := .branch "then", expr := thenBr, parentIndex := some branchParentIdx, edgeStrength := 1, patternSyntax := thenStx }
    let elseNode : RuleNode := { kind := .branch "else", expr := elseBr, parentIndex := some branchParentIdx, edgeStrength := 1, patternSyntax := elseStx }
    return some { nodes := condNodes ++ #[thenNode, elseNode],
                  children := some #[
                    { expr := thenBr, parentNodeIdx := condNodes.size, stx := thenStx },
                    { expr := elseBr, parentNodeIdx := condNodes.size + 1, stx := elseStx }
                  ] }

def conjunctionRule : Rule where
  name := `LeanPrism.DataFlow.TermPatterns.conjunction
  priority := 80
  appliesTo e := isConjunction e && !isIfThenElse e
  run e _ _ := do
    let nodes := flattenConjunction e |>.toArray.mapIdx fun i part =>
      { kind := .conditionPart i, expr := part, edgeStrength := 2 : RuleNode }
    return some { nodes, children := none }

private partial def getLambdaBodyAndBinders : Expr → Array EnclosingBinder → Expr × Array EnclosingBinder
  | .lam name ty body _, binders => getLambdaBodyAndBinders body (binders.push { name, type := ty })
  | e, binders => (e, binders)

def matchDecomposition (shape : MatchShape) (matchStx : Option Syntax)
    (enclosingBinders : Array EnclosingBinder) : DecomposeResult :=
  let scrutineeNodes : Array RuleNode := shape.discriminants[0]?.toArray.map fun scrutinee =>
    { kind := .matchScrutinee, expr := scrutinee, edgeStrength := 2,
      patternSyntax := matchStx.bind getMatchScrutineeSyntax }
  let scrutineeIdx := if scrutineeNodes.isEmpty then none else some 0
  let armNodes : Array RuleNode := shape.arms.mapIdx fun armIdx arm =>
    { kind := .branch s!"arm {armIdx + 1}", expr := arm, parentIndex := scrutineeIdx, edgeStrength := 1,
      armIndex := some armIdx, patternSyntax := matchStx.bind (getMatchAltPatternStx · armIdx) }
  let armChildren : Array ChildExpr := shape.arms.mapIdx fun armIdx arm =>
    let (body, armBinders) := getLambdaBodyAndBinders arm #[]
    { expr := body, parentNodeIdx := scrutineeNodes.size + armIdx, binders := enclosingBinders ++ armBinders,
      stx := matchStx.bind (getMatchAltRhsStx · armIdx) }
  { nodes := scrutineeNodes ++ armNodes, children := some armChildren, nodeBinders := enclosingBinders }

def elaborationLambdaRule : Rule where
  name := `LeanPrism.DataFlow.TermPatterns.elaborationLambda
  priority := 95
  appliesTo := isNestedElaborationLambda
  run e _ stx? := do
    let (matchExpr, binders) := unwrapElaborationLambdas e #[]
    let some shape ← matchShape? matchExpr | return none
    return some (matchDecomposition shape (stx?.bind findMatchSyntax) binders)

def destructuringLetRule : Rule where
  name := `LeanPrism.DataFlow.TermPatterns.destructuringLet
  priority := 92
  appliesTo e := isMatchExpr e
  run e _ stx? := do
    let some stx := stx? | return none
    if !isDestructuringLet stx then return none
    let some shape ← matchShape? e | return none
    let #[arm] := shape.arms | return none
    let scrutineeNodes : Array RuleNode := shape.discriminants[0]?.toArray.map fun scrutinee =>
      { kind := .matchScrutinee, expr := scrutinee, edgeStrength := 2, patternSyntax := getLetValueSyntax stx }
    let scrutineeIdx := if scrutineeNodes.isEmpty then none else some 0
    let (body, binders) := getLambdaBodyAndBinders arm #[]
    let destructNode : RuleNode :=
      { kind := .branch "destruct", expr := arm, parentIndex := scrutineeIdx, edgeStrength := 1,
        patternSyntax := getLetPatternSyntax stx }
    return some { nodes := scrutineeNodes.push destructNode,
                  children := some #[{ expr := body, parentNodeIdx := scrutineeNodes.size, binders,
                                       stx := getLetBodySyntax stx }] }

def matchRule : Rule where
  name := `LeanPrism.DataFlow.TermPatterns.match
  priority := 90
  appliesTo := isMatchExpr
  run e _ stx? := do
    let some shape ← matchShape? e | return none
    return some (matchDecomposition shape (stx?.bind findMatchSyntax) #[])

initialize do
  for rule in #[letRule, lambdaRule, elaborationLambdaRule, destructuringLetRule, ifThenElseRule, conjunctionRule, matchRule] do
    registerRule rule

end LeanPrism.DataFlow.TermPatterns
