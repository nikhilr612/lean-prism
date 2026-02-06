import Lean
import LeanPrism.Protocol
import LeanPrism.Graph
import LeanPrism.Rule

open Lean

namespace LeanPrism.EffectFlow

export LeanPrism (unwrapMdata matchConstHead)

inductive StateEffect where
  | none
  | read
  | write
  | modify
  | error
  deriving Inhabited, BEq

def StateEffect.toString : StateEffect → String
  | .none => "none"
  | .read => "read"
  | .write => "write"
  | .modify => "modify"
  | .error => "error"

structure AnalyzeResult where
  kind : String
  children : Array (Expr × String × Option String) := #[]
  displayExpr : Option Expr := none
  stateEffect : StateEffect := .none
  forward : String := ""
  backward : String := ""
  extraMetadata : List (String × String) := []
  deriving Inhabited

abbrev EffectRule := LeanPrism.Rule AnalyzeResult

initialize registry : LeanPrism.RuleRegistry AnalyzeResult ← do
  let ref ← IO.mkRef #[]
  pure { ref }

def registerRule (rule : EffectRule) : IO Unit := registry.register rule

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

end LeanPrism.EffectFlow
