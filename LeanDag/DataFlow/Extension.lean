import Lean
import LeanDag.DataFlow.Rule

/-!
# Data Flow Rule Environment Extension

This module provides:
- An environment extension for storing registered decomposition rules
- The `@[dataflow_rule]` attribute for registering custom rules
- Functions for retrieving and querying rules

Rules are stored sorted by priority (highest first) for efficient lookup.
-/

open Lean Meta

namespace LeanDag.DataFlow

/-! ## Environment Extension -/

/-- Insert a rule into a sorted array (by priority, descending). -/
def insertRuleSorted (arr : Array Rule) (rule : Rule) : Array Rule :=
  let idx := arr.findIdx? fun r => r.priority < rule.priority
  match idx with
  | some i =>
    -- Insert at index i: take first i elements, add rule, then rest
    let (before, after) := arr.toList.splitAt i
    (before ++ [rule] ++ after).toArray
  | none => arr.push rule

/-- Environment extension storing registered decomposition rules.
    Rules are kept sorted by priority (highest first). -/
initialize dataflowRulesExt : SimpleScopedEnvExtension Rule (Array Rule) ←
  registerSimpleScopedEnvExtension {
    addEntry := insertRuleSorted
    initial := #[]
  }

/-! ## Rule Access API -/

/-- Get rules from the environment extension. -/
def getEnvRules : CoreM (Array Rule) := do
  return dataflowRulesExt.getState (← getEnv)

/-- Get all registered rules, sorted by priority (highest first).
    `builtinRules` should be passed from the Builtin module. -/
def getRulesWithBuiltin (builtinRules : Array Rule) : CoreM (Array Rule) := do
  let envRules ← getEnvRules
  -- Merge and sort by priority
  let allRules := builtinRules ++ envRules
  return allRules.insertionSort fun r1 r2 => r1.priority > r2.priority

/-- Find the first matching rule for an expression (from environment only). -/
def findEnvRule (e : Expr) : CoreM (Option Rule) := do
  let rules ← getEnvRules
  return rules.find? fun r => r.appliesTo e

/-- Find the first matching rule for an expression including built-in rules. -/
def findRuleWithBuiltin (e : Expr) (builtinRules : Array Rule) : CoreM (Option Rule) := do
  let rules ← getRulesWithBuiltin builtinRules
  return rules.find? fun r => r.appliesTo e

/-- Find all matching rules for an expression (for debugging). -/
def findAllRulesWithBuiltin (e : Expr) (builtinRules : Array Rule) : CoreM (Array Rule) := do
  let rules ← getRulesWithBuiltin builtinRules
  return rules.filter fun r => r.appliesTo e

/-- Register a rule in the environment. -/
def registerRule (rule : Rule) : CoreM Unit := do
  modifyEnv fun env => dataflowRulesExt.addEntry env rule

/-! ## Attribute Registration -/

/-- Initialize the `@[dataflow_rule]` attribute for registering custom decomposition rules.

Usage:
```lean
@[dataflow_rule]
def myRule : LeanDag.DataFlow.Rule where
  name := `MyProject.myRule
  priority := 85
  appliesTo e := e.isAppOf ``MyFunction
  decompose e lctx := do
    -- ... custom decomposition logic
```
-/
initialize registerBuiltinAttribute {
  name := `dataflow_rule
  descr := "Register a data flow decomposition rule"
  applicationTime := .afterCompilation
  add := fun declName _stx _kind => do
    let env ← getEnv
    let some info := env.find? declName
      | throwError "unknown declaration '{declName}'"
    -- Check that the declaration has the correct type
    let declType := info.type
    unless declType.isConstOf ``Rule do
      throwError "@[dataflow_rule] can only be applied to declarations of type LeanDag.DataFlow.Rule, got {declType}"
    -- We can't evaluate the rule at attribute time, so we'll need to use a different approach
    -- For now, we'll register a hook that evaluates the rule when the module is imported
    -- This is handled by the builtin_initialize in Builtin.lean
    pure ()
}

end LeanDag.DataFlow
