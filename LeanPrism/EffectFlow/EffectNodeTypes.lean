import Lean
import LeanPrism.Protocol
import LeanPrism.Graph
import LeanPrism.Rule

open Lean
open LeanPrism (LocalBinding)

namespace LeanPrism.EffectFlow

export LeanPrism (matchConstHead)

structure ChildExpr where
  expr : Expr
  edgeKind : String
  edgeLabel : Option String := none
  stx : Option Syntax := none
  deriving Inhabited

structure ChildRef where
  childId : Nat
  edgeKind : String
  edgeLabel : Option String := none
  deriving Inhabited

structure ExprPosition where
  expr : Expr
  startOffset : Nat
  endOffset : Option Nat := none
  deriving Inhabited

structure AnalyzeResult where
  kind : String
  children : Array ChildExpr := #[]
  displayExpr : Option Expr := none
  nodeSyntax : Option Syntax := none
  forward : Option String := none
  forwardExpr : Option Expr := none
  backwardExpr : Option Expr := none
  extraMetadata : List (String × String) := []
  deriving Inhabited

abbrev EffectRule := LeanPrism.Rule AnalyzeResult

initialize registry : LeanPrism.RuleRegistry AnalyzeResult ← do
  let ref ← IO.mkRef #[]
  pure { ref }

def registerRule (rule : EffectRule) : IO Unit := registry.register rule

def getMetadataStr (metadata : Option Json) (key : String) : Option String :=
  metadata.bind fun j => j.getObjValAs? String key |>.toOption

def addToMetadata (metadata : Option Json) (key : String) (value : String) : Json :=
  match metadata with
  | none => Json.mkObj [(key, value)]
  | some j =>
    match j with
    | .obj kvs => .obj (kvs.insert key (.str value))
    | _ => Json.mkObj [(key, value)]

structure EffectValue where
  kind : String
  value : String
  deriving Inhabited

instance : ToJson EffectValue where
  toJson e := Json.mkObj [("kind", e.kind), ("value", e.value)]

structure DeferredEffect where
  kind : String
  expr : Expr
  lctx : LocalContext
  deriving Inhabited

structure EffectNode where
  id : Nat
  expr : Expr
  displayExpr : Expr
  lctx : LocalContext
  bindings : Array LocalBinding := #[]
  kind : String
  forwards : Array EffectValue := #[]
  forwardExprs : Array DeferredEffect := #[]
  backwardExprs : Array DeferredEffect := #[]
  position : Option Nat := none
  endPosition : Option Nat := none
  children : Array ChildRef := #[]
  parent : Option Nat := none
  depth : Nat := 0
  extraMetadata : List (String × String) := []
  deriving Inhabited

structure TraverseState where
  nodes : Array EffectNode := #[]
  nextId : Nat := 0
  depth : Nat := 0
  maxDepth : Nat := 100
  allPositions : Array ExprPosition := #[]
  unfoldedNames : Std.HashSet Name := {}
  deriving Inhabited

abbrev TraverseM := StateT TraverseState MetaM

end LeanPrism.EffectFlow
