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

def EffectKind.effectBind := "effectBind"
def EffectKind.stateRead := "stateRead"
def EffectKind.stateWrite := "stateWrite"
def EffectKind.stateModify := "stateModify"
def EffectKind.effectReturn := "effectReturn"
def EffectKind.effectThrow := "effectThrow"
def EffectKind.effectCatch := "effectCatch"
def EffectKind.pure := "pure"

/-! ## EffectFlow Edge Kind Constants -/

def EdgeKind.dataFlow := "data_flow"
def EdgeKind.controlFlow := "control_flow"
def EdgeKind.effectFlow := "effect_flow"
def EdgeKind.errorPropagation := "error_propagation"
def EdgeKind.earlyReturn := "early_return"

/-! ## EffectFlow Metadata Key Constants -/

def MetaKey.forward := "forward"
def MetaKey.backward := "backward"
def MetaKey.bindingsRead := "bindings_read"
def MetaKey.bindingsWritten := "bindings_written"
def MetaKey.monadStack := "monad_stack"

/-! ## DataFlow Node Kind Constants -/

def DataFlowKind.binding := "binding"
def DataFlowKind.lambda := "lambda"
def DataFlowKind.branch := "branch"
def DataFlowKind.condition := "condition"
def DataFlowKind.conditionPart := "conditionPart"
def DataFlowKind.matchScrutinee := "matchScrutinee"
def DataFlowKind.result := "result"

/-! ## Proof Node Kind Constants -/

def ProofKind.tactic := "tactic"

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
