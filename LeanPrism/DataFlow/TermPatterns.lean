import Lean
import LeanPrism.DataFlow.Types
import LeanPrism.NameUtils

open Lean Meta

namespace LeanPrism.DataFlow.TermPatterns

def getMatchAltPatternStx (matchStx : Syntax) (armIdx : Nat) : Option Syntax :=
  if matchStx.getKind != `Lean.Parser.Term.match then none
  else
    let matchAlts := matchStx[5]
    let alts := matchAlts[0].getArgs
    if h : armIdx < alts.size then
      some alts[armIdx][1]
    else none

def isIfThenElse (e : Expr) : Bool :=
  match (Expr.consumeMData e).getAppFn with
  | .const name _ => name == ``ite || name == ``dite
  | _ => false

def getIfThenElseBranches (e : Expr) : Option (Expr × Expr × Expr) :=
  let e := Expr.consumeMData e
  let args := e.getAppArgs
  match e.getAppFn with
  | .const name _ =>
    if (name == ``ite || name == ``dite) && args.size >= 5
    then some (args[1]!, args[3]!, args[4]!)
    else none
  | _ => none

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

def getMatchScrutinee (e : Expr) : Option Expr :=
  let args := (Expr.consumeMData e).getAppArgs
  if args.size >= 2 then some args[1]! else none

def getMatchArms (e : Expr) : Array Expr :=
  let args := (Expr.consumeMData e).getAppArgs
  if args.size > 2 then args.extract 2 args.size else #[]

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
  let cond := Expr.consumeMData cond
  let args := cond.getAppArgs
  match cond.getAppFn with
  | .const name _ => if name == ``Eq && args.size >= 2 then args[1]! else cond
  | _ => cond

def letRule : Rule where
  name := `LeanPrism.DataFlow.TermPatterns.let
  priority := 100
  appliesTo := Expr.isLet
  run e _ _ := pure <| match e with
    | .letE name ty value body _ =>
      some { nodes := #[{ kind := .binding name, expr := value, edgeStrength := 3 }],
             children := some #[(body, 0, #[{ name, type := ty }])] }
    | _ => none

def lambdaRule : Rule where
  name := `LeanPrism.DataFlow.TermPatterns.lambda
  priority := 100
  appliesTo e := e.isLambda && !isElaborationLambda e && !isNestedElaborationLambda e
  run e _ _ := pure <| match e with
    | .lam name ty body _ =>
      some { nodes := #[{ kind := .lambda name, expr := e, edgeStrength := 3 }],
             children := some #[(body, 0, #[{ name, type := ty }])] }
    | _ => none

def ifThenElseRule : Rule where
  name := `LeanPrism.DataFlow.TermPatterns.ifThenElse
  priority := 90
  appliesTo := isIfThenElse
  run e _ _ := do
    let some (cond, thenBr, elseBr) := getIfThenElseBranches e | return none
    let condParts := flattenConjunction (extractBoolCondition cond)
    let condNodes : Array RuleNode := condParts.toArray.mapIdx fun i part =>
      { kind := .conditionPart i, expr := part,
        parentIndex := if i == 0 then none else some (i - 1), edgeStrength := 2 }
    let branchParentIdx := condNodes.size - 1
    let thenNode : RuleNode := { kind := .branch "then", expr := thenBr, parentIndex := some branchParentIdx, edgeStrength := 1 }
    let elseNode : RuleNode := { kind := .branch "else", expr := elseBr, parentIndex := some branchParentIdx, edgeStrength := 1 }
    return some { nodes := condNodes ++ #[thenNode, elseNode],
                  children := some #[(thenBr, condNodes.size, #[]), (elseBr, condNodes.size + 1, #[])] }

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

def elaborationLambdaRule : Rule where
  name := `LeanPrism.DataFlow.TermPatterns.elaborationLambda
  priority := 95
  appliesTo e := isNestedElaborationLambda e && !isElaborationLambda e
  run e _ stx? := do
    let (matchExpr, binders) := unwrapElaborationLambdas e #[]
    if !isMatchExpr matchExpr then return none
    let scrutinee := getMatchScrutinee matchExpr
    let arms := getMatchArms matchExpr
    let mut nodes : Array RuleNode := #[]
    if let some scrut := scrutinee then
      nodes := nodes.push { kind := .matchScrutinee, expr := scrut, edgeStrength := 2 }
    let scrutineeIdx := if scrutinee.isSome then some 0 else none
    let mut armChildren : Array (Expr × Nat × Array EnclosingBinder) := #[]
    for i in [:arms.size] do
      let (body, armBinders) := getLambdaBodyAndBinders arms[i]! #[]
      let nodeIdx := nodes.size
      let patStx := stx?.bind fun s => getMatchAltPatternStx s i
      nodes := nodes.push { kind := .branch s!"arm {i + 1}", expr := arms[i]!, parentIndex := scrutineeIdx, edgeStrength := 1, armIndex := some i, patternSyntax := patStx }
      armChildren := armChildren.push (body, nodeIdx, binders ++ armBinders)
    return some { nodes, children := some armChildren, nodeBinders := binders }

def matchRule : Rule where
  name := `LeanPrism.DataFlow.TermPatterns.match
  priority := 90
  appliesTo := isMatchExpr
  run e _ stx? := do
    let scrutinee := getMatchScrutinee e
    let arms := getMatchArms e
    let mut nodes : Array RuleNode := #[]
    if let some scrut := scrutinee then
      nodes := nodes.push { kind := .matchScrutinee, expr := scrut, edgeStrength := 2 }
    let scrutineeIdx := if scrutinee.isSome then some 0 else none
    let mut armChildren : Array (Expr × Nat × Array EnclosingBinder) := #[]
    for i in [:arms.size] do
      let (body, binders) := getLambdaBodyAndBinders arms[i]! #[]
      let nodeIdx := nodes.size
      let patStx := stx?.bind fun s => getMatchAltPatternStx s i
      nodes := nodes.push { kind := .branch s!"arm {i + 1}", expr := arms[i]!, parentIndex := scrutineeIdx, edgeStrength := 1, armIndex := some i, patternSyntax := patStx }
      armChildren := armChildren.push (body, nodeIdx, binders)
    return some { nodes, children := some armChildren }

initialize do
  for rule in #[letRule, lambdaRule, elaborationLambdaRule, ifThenElseRule, conjunctionRule, matchRule] do
    registerRule rule

end LeanPrism.DataFlow.TermPatterns
