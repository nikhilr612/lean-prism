import Lean
import LeanDag.Protocol
import LeanDag.Graph
import LeanDag.Rule

/-!
# Effect Flow Core Types

This module defines the core types for the effect flow decomposition framework.

Each monadic operation (bind, get, put, throw, catch) is decomposed into:
- Return component: what the operation produces as its result
- Effect component: what state changes are given back to the environment
-/

open Lean

namespace LeanDag.EffectFlow

-- Re-export unwrapMdata from LeanDag.Rule for backwards compatibility
export LeanDag (unwrapMdata matchConstHead)

/-! ## Effect Analysis Result -/

/-- State effect type for classifying how an operation affects state -/
inductive StateEffect where
  | none      -- No state effect (pure computation)
  | read      -- Reads state without modifying
  | write     -- Writes/replaces state
  | modify    -- Modifies state via function
  | error     -- Error/exception effect
  deriving Inhabited, BEq

def StateEffect.toString : StateEffect → String
  | .none => "none"
  | .read => "read"
  | .write => "write"
  | .modify => "modify"
  | .error => "error"

/-- Result of analyzing an expression for effects.
    Used by rules to return the decomposition of an effectful expression.

    Return/effect decomposition of a monadic operation:
    - Forward: what the operation produces as its result
    - Backward: what state changes are given back to the environment -/
structure AnalyzeResult where
  /-- Node kind (e.g., "stateRead", "effectBind") -/
  kind : String
  /-- Child expressions with edge metadata -/
  children : Array (Expr × String × Option String) := #[]  -- (expr, edgeKind, edgeLabel)
  /-- Expression to display as node content (overrides default of showing full expr) -/
  displayExpr : Option Expr := none
  /-- Type of state effect -/
  stateEffect : StateEffect := .none
  /-- What the operation returns (e.g., "s" for get, "()" for set) -/
  forward : String := ""
  /-- What state effect it has (e.g., new state value for set) -/
  backward : String := ""
  /-- Additional metadata key-value pairs -/
  extraMetadata : List (String × String) := []
  deriving Inhabited

/-! ## Effect Rule Type Alias -/

/-- A rule for analyzing effectful expressions.

Like DataFlow rules, but specialized for monadic effect analysis.
Each rule handles a specific monadic pattern and extracts return/effect
decompositions.

This is an alias for `LeanDag.Rule AnalyzeResult` with the generic `run` field
used as the `analyze` function.

- `name`: Unique identifier for this rule
- `priority`: Higher priority rules are checked first (default: 100)
- `appliesTo`: Predicate that determines if this rule applies
- `run` (analyze): Extracts the effect structure from the expression
-/
abbrev EffectRule := LeanDag.Rule AnalyzeResult

/-- Global registry of effect rules. -/
initialize registry : LeanDag.RuleRegistry AnalyzeResult ← do
  let ref ← IO.mkRef #[]
  pure { ref }

/-- Convenience alias for registering rules. -/
def registerRule (rule : EffectRule) : IO Unit := registry.register rule

/-! ## Metadata Helpers -/

def mkEffectMetadata (forward backward : String) : Json :=
  Json.mkObj [("forward", forward), ("backward", backward)]

def getMetadataStr (metadata : Option Json) (key : String) : Option String :=
  metadata.bind fun j => j.getObjValAs? String key |>.toOption

def addToMetadata (metadata : Option Json) (key : String) (value : String) : Json :=
  match metadata with
  | none => Json.mkObj [(key, value)]
  | some j =>
    match j with
    | .obj kvs => .obj (kvs.insert key (.str value))
    | _ => Json.mkObj [(key, value)]

end LeanDag.EffectFlow
