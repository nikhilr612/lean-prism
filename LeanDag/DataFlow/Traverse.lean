import Lean
import LeanDag.DataFlow.Extension
import LeanDag.DataFlow.Builtin

/-!
# Data Flow Expression Traversal

This module provides the main traversal function that decomposes expressions
using registered rules. The traversal:

1. Finds the highest-priority matching rule for an expression
2. Applies the rule to get nodes and children
3. Recursively processes children
4. Handles automatic recursion when rules don't specify explicit children

The result is a flat array of `ProtoNode`s that can be converted to the
final DAG representation.
-/

open Lean Meta

namespace LeanDag.DataFlow

/-! ## Traversal State -/

/-- State maintained during traversal. -/
structure TraverseState where
  /-- All nodes collected so far -/
  nodes : Array ProtoNode := #[]
  /-- Current depth in the tree -/
  depth : Nat := 0
  /-- Maximum recursion depth (to prevent infinite loops) -/
  maxDepth : Nat := 100
  deriving Inhabited

/-- Monad for traversal with state. -/
abbrev TraverseM := StateT TraverseState MetaM

/-! ## Main Traversal -/

/-- Decompose an expression using registered rules.

This is the main entry point for expression decomposition. It:
1. Checks if we've exceeded max depth (returns empty if so)
2. Finds a matching rule for the expression
3. If found: applies the rule and recurses into specified children
4. If not found: uses automatic recursion into default children

Returns the accumulated nodes from this expression and all its descendants.
-/
partial def decomposeExpr (e : Expr) (lctx : LocalContext) : TraverseM (Array ProtoNode) := do
  let state ← get

  -- Check depth limit
  if state.depth >= state.maxDepth then
    return #[]

  -- Find matching rule (check built-in rules first, then environment rules)
  let rule? ← findRuleWithBuiltin e Builtin.builtinRules

  match rule? with
  | some rule =>
    -- Apply the rule
    match ← rule.decompose e lctx with
    | some result =>
      -- Add nodes from this rule
      let nodes := result.nodes

      -- Determine children to recurse into
      let children := result.children.getD (getDefaultChildren e)

      -- Recurse into children
      let mut childNodes : Array ProtoNode := #[]
      modify fun s => { s with depth := s.depth + 1 }
      for child in children do
        let subNodes ← decomposeExpr child lctx
        childNodes := childNodes ++ subNodes
      modify fun s => { s with depth := s.depth - 1 }

      return nodes ++ childNodes

    | none =>
      -- Rule matched but decompose returned none - use automatic recursion
      automaticRecurse e lctx

  | none =>
    -- No rule matched - use automatic recursion
    automaticRecurse e lctx

where
  /-- Perform automatic recursion into default children. -/
  automaticRecurse (e : Expr) (lctx : LocalContext) : TraverseM (Array ProtoNode) := do
    let children := getDefaultChildren e
    if children.isEmpty then
      return #[]
    else
      let mut childNodes : Array ProtoNode := #[]
      modify fun s => { s with depth := s.depth + 1 }
      for child in children do
        let subNodes ← decomposeExpr child lctx
        childNodes := childNodes ++ subNodes
      modify fun s => { s with depth := s.depth - 1 }
      return childNodes

/-- Decompose an expression starting from initial state.
    Returns all nodes found during traversal. -/
def decompose (e : Expr) (lctx : LocalContext) (maxDepth : Nat := 100) : MetaM (Array ProtoNode) := do
  let (nodes, _) ← decomposeExpr e lctx |>.run { maxDepth }
  return nodes

/-! ## Significant Expression Filter -/

/-- Check if an expression is "significant" for data flow visualization.
    We want: let-bindings, lambda abstractions, if-then-else, match.
    We DON'T want: internal elaboration details, trivial applications. -/
def isSignificantExpr (e : Expr) : Bool :=
  match e with
  | .letE .. => true
  | .lam .. => true
  | .mdata _ inner => isSignificantExpr inner
  | .app .. => Builtin.isIfThenElse e || Builtin.isMatchExpr e
  | _ => false

/-- Decompose only significant expressions, skipping internal details. -/
partial def decomposeSignificant (e : Expr) (lctx : LocalContext) : TraverseM (Array ProtoNode) := do
  let state ← get

  if state.depth >= state.maxDepth then
    return #[]

  if isSignificantExpr e then
    -- This expression is significant - decompose it normally
    decomposeExpr e lctx
  else
    -- Not significant - just recurse into children without creating nodes
    let children := getDefaultChildren e
    let mut childNodes : Array ProtoNode := #[]
    modify fun s => { s with depth := s.depth + 1 }
    for child in children do
      let subNodes ← decomposeSignificant child lctx
      childNodes := childNodes ++ subNodes
    modify fun s => { s with depth := s.depth - 1 }
    return childNodes

/-- Decompose expression, only keeping significant nodes.
    This is the recommended entry point for visualization. -/
def decomposeForVisualization (e : Expr) (lctx : LocalContext) (maxDepth : Nat := 100) : MetaM (Array ProtoNode) := do
  let (nodes, _) ← decomposeSignificant e lctx |>.run { maxDepth }
  return nodes

end LeanDag.DataFlow
