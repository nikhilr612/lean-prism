import Lean
import LeanDag.Protocol

/-!
# Data Flow Decomposition Core Types

This module defines the core types for the extensible data flow decomposition framework,
inspired by semantic tableaux rules for logical connectives.

Each expression form (let, lambda, if, match, etc.) has a decomposition rule that
extracts data flow structure from the expression.
-/

open Lean

namespace LeanDag.DataFlow

/-! ## Node Types -/

/-- Kind of node in the data flow graph. -/
inductive NodeKind where
  /-- Let binding: `let x := v; body` -/
  | binding (name : Name)
  /-- Lambda abstraction: `fun x => body` -/
  | lambda (name : Name)
  /-- Branch in control flow (then/else/match arm) -/
  | branch (label : String)
  /-- Condition being tested -/
  | condition
  /-- Part of a compound condition (e.g., left side of &&) -/
  | conditionPart (index : Nat)
  /-- Match scrutinee -/
  | matchScrutinee
  /-- Final expression (leaf node) -/
  | result
  deriving Inhabited, BEq, Repr

/-- Convert NodeKind to a display string. -/
def NodeKind.toString : NodeKind → String
  | .binding name => s!"let {name}"
  | .lambda name => s!"fun {name}"
  | .branch label => label
  | .condition => "condition"
  | .conditionPart i => s!"condition[{i}]"
  | .matchScrutinee => "match"
  | .result => "result"

instance : ToString NodeKind := ⟨NodeKind.toString⟩

/-! ## Decomposition Result -/

/-- A node produced by decomposition, before ID assignment. -/
structure ProtoNode where
  /-- Kind of this node -/
  kind : NodeKind
  /-- The expression at this node -/
  expr : Expr
  /-- Source position as byte offset (if available) -/
  position : Option Nat := none
  deriving Inhabited

/-- Result of decomposing an expression.

A decomposition rule returns:
- `nodes`: The nodes extracted from this expression
- `children`: Optional explicit child expressions to recurse into.
  If `none`, the framework uses default children based on expression structure.
- `displayExpr`: Optional expression for label display (with children elided).
-/
structure DecomposeResult where
  /-- Nodes produced by this decomposition -/
  nodes : Array ProtoNode
  /-- Child expressions to recursively process.
      `none` means use default children for this expression type. -/
  children : Option (Array Expr) := none
  /-- Optional expression for label display (children can be elided).
      If `none`, the full expression is pretty-printed. -/
  displayExpr : Option Expr := none
  deriving Inhabited

/-- Empty decomposition result (rule doesn't apply). -/
def DecomposeResult.empty : DecomposeResult :=
  { nodes := #[], children := none }

/-- Single node with default children. -/
def DecomposeResult.single (kind : NodeKind) (expr : Expr) (pos : Option Nat := none) : DecomposeResult :=
  { nodes := #[{ kind, expr, position := pos }], children := none }

/-- Single node with explicit children. -/
def DecomposeResult.withChildren (kind : NodeKind) (expr : Expr) (children : Array Expr) (pos : Option Nat := none) : DecomposeResult :=
  { nodes := #[{ kind, expr, position := pos }], children := some children }

/-- Single node with explicit children and display expression. -/
def DecomposeResult.withDisplay (kind : NodeKind) (expr : Expr) (children : Array Expr) (displayExpr : Expr) (pos : Option Nat := none) : DecomposeResult :=
  { nodes := #[{ kind, expr, position := pos }], children := some children, displayExpr := some displayExpr }

/-! ## Expression Utilities -/

/-- Unwrap mdata wrappers from an expression. -/
def unwrapMdata : Expr → Expr
  | .mdata _ inner => unwrapMdata inner
  | e => e

/-! ## Default Children Extraction -/

/-- Get default child expressions for automatic recursion.
    This defines what subexpressions are visited when a rule doesn't specify explicit children. -/
def getDefaultChildren (e : Expr) : Array Expr :=
  match e with
  | .app fn arg => #[fn, arg]
  | .lam _ _ body _ => #[body]
  | .letE _ _ value body _ => #[value, body]
  | .forallE _ _ body _ => #[body]
  | .mdata _ inner => #[inner]
  | .proj _ _ struct => #[struct]
  | _ => #[]

end LeanDag.DataFlow
