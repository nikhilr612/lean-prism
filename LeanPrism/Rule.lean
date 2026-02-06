import Lean

open Lean Meta

namespace LeanPrism

/-- A generic rule for analyzing expressions. Rules are checked in priority order
    (highest first) and the first matching rule is applied. -/
structure Rule (Result : Type) where
  name : Name
  priority : Nat := 100
  appliesTo : Expr → Bool
  run : Expr → LocalContext → MetaM (Option Result)
  deriving Inhabited

/-- A registry for rules of a specific result type. -/
structure RuleRegistry (R : Type) where
  ref : IO.Ref (Array (Rule R))
  deriving Nonempty

namespace RuleRegistry

private def insertSorted (rules : Array (Rule R)) (rule : Rule R) : Array (Rule R) :=
  let idx := rules.findIdx? fun r => r.priority < rule.priority
  match idx with
  | some i =>
    let (before, after) := rules.toList.splitAt i
    (before ++ [rule] ++ after).toArray
  | none => rules.push rule

def getRules (reg : RuleRegistry R) : IO (Array (Rule R)) :=
  reg.ref.get

def findRule (reg : RuleRegistry R) (e : Expr) : IO (Option (Rule R)) :=
  (·.find? fun r => r.appliesTo e) <$> reg.getRules

def register (reg : RuleRegistry R) (rule : Rule R) : IO Unit :=
  reg.ref.modify (insertSorted · rule)

end RuleRegistry

def unwrapMdata : Expr → Expr
  | .mdata _ inner => unwrapMdata inner
  | e => e

/-- Match expression head constant against names or suffixes. -/
def matchConstHead (e : Expr) (names : List Name) (suffixes : List String := []) : Bool :=
  let e := unwrapMdata e
  match e.getAppFn with
  | .const name _ =>
    let nameStr := name.toString
    names.any (· == name) || suffixes.any (nameStr.endsWith ·)
  | _ => false

/-- Check if any rule applies (pure version for filtering). -/
def anyRuleApplies (rules : Array (Rule R)) (e : Expr) : Bool :=
  let e := unwrapMdata e
  rules.any fun r => r.appliesTo e

end LeanPrism
