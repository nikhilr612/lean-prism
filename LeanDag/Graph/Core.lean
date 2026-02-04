import Lean
import LeanDag.Protocol

/-!
# Graph Helpers

This module provides helper functions and constants for working with the
protocol's graph types (GraphNode, GraphEdge, GenericDag).

The actual types are generated from the JSON schema in Protocol.lean.
This module just provides convenience functions and constants for display styles,
node kinds, and edge kinds.
-/

open Lean

namespace LeanDag.Graph

/-! ## EffectFlow Node Kind Constants -/

namespace EffectKind
def effectBind := "effectBind"
def effectBranch := "effectBranch"
def stateRead := "stateRead"
def stateWrite := "stateWrite"
def stateModify := "stateModify"
def effectReturn := "effectReturn"
def effectThrow := "effectThrow"
def effectCatch := "effectCatch"
def effectPure := "pure"
end EffectKind

/-! ## EffectFlow Edge Kind Constants -/

namespace EdgeKind
def dataFlow := "data_flow"
def controlFlow := "control_flow"
def effectFlow := "effect_flow"
def errorPropagation := "error_propagation"
def earlyReturn := "early_return"
def continuation := "continuation"
end EdgeKind

/-! ## EffectFlow Metadata Key Constants -/

namespace MetaKey
def forward := "forward"
def backward := "backward"
def bindingsRead := "bindings_read"
def bindingsWritten := "bindings_written"
def monadStack := "monad_stack"
end MetaKey

/-! ## DataFlow Node Kind Constants -/

namespace DataFlowKind
def binding := "binding"
def lambda := "lambda"
def branch := "branch"
def condition := "condition"
def conditionPart := "conditionPart"
def matchScrutinee := "matchScrutinee"
def result := "result"
def application := "application"
end DataFlowKind

/-! ## Proof Node Kind Constants -/

namespace ProofKind
def tactic := "tactic"
end ProofKind

/-! ## Metadata Helpers -/

/-- Create metadata JSON for effect nodes with forward/backward interpretations. -/
def mkEffectMetadata (forward backward : String) : Json :=
  Json.mkObj [(MetaKey.forward, forward), (MetaKey.backward, backward)]

/-- Get a string value from metadata JSON. -/
def getMetadataStr (metadata : Option Json) (key : String) : Option String :=
  metadata.bind fun j => j.getObjValAs? String key |>.toOption

/-- Add a key-value pair to metadata JSON. -/
def addToMetadata (metadata : Option Json) (key : String) (value : String) : Json :=
  match metadata with
  | none => Json.mkObj [(key, value)]
  | some j =>
    match j with
    | .obj kvs => .obj (kvs.insert key (.str value))
    | _ => Json.mkObj [(key, value)]

end LeanDag.Graph
