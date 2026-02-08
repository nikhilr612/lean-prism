import Lean
import JsonSchemaToLean


open Lean

namespace LeanPrism


gen_types_from_schema "../protocol-schema.json"

instance : ToString DisplayStyle where
  toString z :=  match z with
    | .effectflow => "effect flow style"
    | .dataflow => "data flow style"
    | _ => "generic style"

open Lean.Widget (DiffTag)

def DiffStatus.fromWidgetDiffTag : DiffTag → DiffStatus
  | .wasChanged | .willChange => .changed
  | .wasDeleted | .willDelete => .removed
  | .wasInserted | .willInsert => .added

instance : Coe DiffTag DiffStatus := ⟨DiffStatus.fromWidgetDiffTag⟩

/-! ## Position Conversion Functions -/

def LineCharacterPosition.toLspPosition (p : LineCharacterPosition) : Lsp.Position :=
  ⟨p.line, p.character⟩

def LineCharacterPosition.fromLspPosition (p : Lsp.Position) : LineCharacterPosition :=
  ⟨p.line, p.character⟩

instance : Coe LineCharacterPosition Lsp.Position := ⟨LineCharacterPosition.toLspPosition⟩
instance : Coe Lsp.Position LineCharacterPosition := ⟨LineCharacterPosition.fromLspPosition⟩

/-! ## RichText Extension Methods -/

def RichText.plain (s : String) : RichText := .text s

def RichText.withDiff (t : RichText) (status : DiffStatus) : RichText :=
  .diff status t

partial def RichText.toPlainText : RichText → String
  | .text s => s
  | .append children => String.join (children.toList.map (·.toPlainText))
  | .diff _ content => content.toPlainText

def RichText.isEmpty (t : RichText) : Bool :=
  t.toPlainText.isEmpty

instance : ToString RichText where
  toString t := t.toPlainText

instance : Coe String RichText := ⟨RichText.text⟩

/-! ## GraphNode and GenericDag instances -/

instance : BEq GraphEdge where
  beq a b := a.target == b.target && a.label == b.label && a.kind == b.kind

instance : BEq GraphNode where
  beq a b := a.id == b.id

instance : BEq GenericDag where
  beq a b := a.nodes == b.nodes && a.rootNodeId == b.rootNodeId && a.displayStyle == b.displayStyle

/-! ## GenericDag Helper Functions -/

def GenericDag.isEmpty (dag : GenericDag) : Bool :=
  dag.nodes.isEmpty

def GenericDag.len (dag : GenericDag) : Nat :=
  dag.nodes.size

def GenericDag.get (dag : GenericDag) (id : Nat) : Option GraphNode :=
  dag.nodes.find? (·.id == id)




end LeanPrism
