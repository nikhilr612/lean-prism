import Lean
import LeanDag.EffectFlow.Core

/-!
# Effect Flow Rule Environment Extension

This module provides:
- An environment extension for storing registered effect rules
- The `@[effect_rule]` attribute for registering custom rules
- Functions for retrieving and querying rules
-/

open Lean Meta

namespace LeanDag.EffectFlow

/-! ## Environment Extension -/

/-- Insert a rule into a sorted array (by priority, descending). -/
def insertRuleSorted (arr : Array EffectRule) (rule : EffectRule) : Array EffectRule :=
  let idx := arr.findIdx? fun r => r.priority < rule.priority
  match idx with
  | some i =>
    let (before, after) := arr.toList.splitAt i
    (before ++ [rule] ++ after).toArray
  | none => arr.push rule

/-- Environment extension storing registered effect rules.
    Rules are kept sorted by priority (highest first). -/
initialize effectRulesExt : SimpleScopedEnvExtension EffectRule (Array EffectRule) ←
  registerSimpleScopedEnvExtension {
    addEntry := insertRuleSorted
    initial := #[]
  }

/-! ## Rule Access API -/

/-- Get rules from the environment extension. -/
def getEnvRules : CoreM (Array EffectRule) := do
  return effectRulesExt.getState (← getEnv)

/-- Get all registered rules, sorted by priority (highest first).
    `builtinRules` should be passed from the Builtin module. -/
def getRulesWithBuiltin (builtinRules : Array EffectRule) : CoreM (Array EffectRule) := do
  let envRules ← getEnvRules
  let allRules := builtinRules ++ envRules
  return allRules.insertionSort fun r1 r2 => r1.priority > r2.priority

/-- Find the first matching rule for an expression (from environment only). -/
def findEnvRule (e : Expr) : CoreM (Option EffectRule) := do
  let rules ← getEnvRules
  return rules.find? fun r => r.appliesTo e

/-- Find the first matching rule for an expression including built-in rules. -/
def findRuleWithBuiltin (e : Expr) (builtinRules : Array EffectRule) : CoreM (Option EffectRule) := do
  let rules ← getRulesWithBuiltin builtinRules
  return rules.find? fun r => r.appliesTo e

/-- Register a rule in the environment. -/
def registerRule (rule : EffectRule) : CoreM Unit := do
  modifyEnv fun env => effectRulesExt.addEntry env rule

/-! ## Attribute Registration -/

/-- Initialize the `@[effect_rule]` attribute for registering custom effect rules.

Usage:
```lean
@[effect_rule]
def myRule : LeanDag.EffectFlow.EffectRule where
  name := `MyProject.myRule
  priority := 85
  appliesTo e := e.isAppOf ``MyMonadOp
  analyze e lctx := do
    -- ... custom analysis logic
```
-/
initialize registerBuiltinAttribute {
  name := `effect_rule
  descr := "Register an effect flow analysis rule"
  applicationTime := .afterCompilation
  add := fun declName _stx _kind => do
    let env ← getEnv
    let some info := env.find? declName
      | throwError "unknown declaration '{declName}'"
    let declType := info.type
    unless declType.isConstOf ``EffectRule do
      throwError "@[effect_rule] can only be applied to declarations of type LeanDag.EffectFlow.EffectRule, got {declType}"
    pure ()
}

end LeanDag.EffectFlow
