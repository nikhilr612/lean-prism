import Lean

/-!
# Generic Rule Framework

This module provides a generic rule structure and registry operations that can be
shared between DataFlow and EffectFlow (and future) decomposition frameworks.

## Generic Rule Structure

Rules are parameterized by their result type, allowing the same registry code
to work with different decomposition frameworks:

```lean
abbrev DataFlowRule := Rule DecomposeResult
abbrev EffectRule := Rule AnalyzeResult
```

## Expression Utilities

Common utilities for working with expressions in rule predicates:
- `unwrapMdata`: Remove mdata wrappers
- `matchConstHead`: Match expression head against constant names
-/

open Lean Meta

namespace LeanDag

/-! ## Generic Rule Structure -/

/-- A generic rule for analyzing expressions.

Rules are checked in priority order (highest first) and the first matching
rule is applied.

- `name`: Unique identifier for this rule
- `priority`: Higher priority rules are checked first (default: 100)
- `appliesTo`: Predicate that determines if this rule applies to an expression
- `run`: Extracts structure from the expression, returns `none` if rule doesn't apply
-/
structure Rule (Result : Type) where
  /-- Unique name for this rule -/
  name : Name
  /-- Higher priority rules are checked first -/
  priority : Nat := 100
  /-- Predicate: does this rule apply to the expression? -/
  appliesTo : Expr → Bool
  /-- Analyze the expression and extract structure.
      Takes the expression and local context.
      Returns `none` if the rule doesn't actually apply. -/
  run : Expr → LocalContext → MetaM (Option Result)
  deriving Inhabited

/-- Compare rules by priority (higher first). -/
def Rule.compareByPriority (r1 r2 : Rule R) : Ordering :=
  compare r2.priority r1.priority  -- Note: reversed for descending order

/-! ## Rule Registry -/

/-- A registry for rules of a specific result type.
    Encapsulates the ref and provides standard operations. -/
structure RuleRegistry (R : Type) where
  ref : IO.Ref (Array (Rule R))
  deriving Nonempty

namespace RuleRegistry

/-- Insert a rule maintaining priority order (highest first). -/
private def insertSorted (rules : Array (Rule R)) (rule : Rule R) : Array (Rule R) :=
  let idx := rules.findIdx? fun r => r.priority < rule.priority
  match idx with
  | some i =>
    let (before, after) := rules.toList.splitAt i
    (before ++ [rule] ++ after).toArray
  | none => rules.push rule

/-- Get all registered rules, sorted by priority (highest first). -/
def getRules (reg : RuleRegistry R) : IO (Array (Rule R)) :=
  reg.ref.get

/-- Find the first matching rule for an expression. -/
def findRule (reg : RuleRegistry R) (e : Expr) : IO (Option (Rule R)) :=
  (·.find? fun r => r.appliesTo e) <$> reg.getRules

/-- Find all matching rules for an expression (for debugging). -/
def findAllRules (reg : RuleRegistry R) (e : Expr) : IO (Array (Rule R)) :=
  (·.filter fun r => r.appliesTo e) <$> reg.getRules

/-- Check if any registered rule applies to an expression. -/
def anyRuleApplies (reg : RuleRegistry R) (e : Expr) : IO Bool :=
  (·.any fun r => r.appliesTo e) <$> reg.getRules

/-- Register a rule. Can be called from `initialize` blocks. -/
def register (reg : RuleRegistry R) (rule : Rule R) : IO Unit :=
  reg.ref.modify (insertSorted · rule)

end RuleRegistry

/-! ## Expression Utilities -/

/-- Unwrap mdata wrappers from an expression. -/
def unwrapMdata : Expr → Expr
  | .mdata _ inner => unwrapMdata inner
  | e => e

/-- Check if an expression's head constant matches any of the given names or suffixes.

    This is useful for detecting monadic operations that may have multiple names:
    ```lean
    def isMonadBind := matchConstHead · [``Bind.bind] [".bind"]
    def isStateGet := matchConstHead · [``StateT.get, ``MonadState.get] [".get"]
    ```
-/
def matchConstHead (e : Expr) (names : List Name) (suffixes : List String := []) : Bool :=
  let e := unwrapMdata e
  match e.getAppFn with
  | .const name _ =>
    let nameStr := name.toString
    names.any (· == name) || suffixes.any (nameStr.endsWith ·)
  | _ => false

/-- Check if any rule in the array applies to an expression (pure version for filtering). -/
def anyRuleApplies (rules : Array (Rule R)) (e : Expr) : Bool :=
  let e := unwrapMdata e
  rules.any fun r => r.appliesTo e

end LeanDag
