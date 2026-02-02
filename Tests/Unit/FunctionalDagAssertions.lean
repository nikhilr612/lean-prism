import Lean
import LeanDag
import Tests.Harness

namespace Tests.Unit.FunctionalDagAssertions

open Lean LeanDag Tests.Harness

/-! ## Given Pane Assertions (Initial Bindings / Function Parameters) -/

/-- Assert that the Given pane displays the expected bindings as "name: type" strings. -/
def assertGivenPane (dag : CompleteFunctionalDag) (expected : List String) : IO Unit := do
  let actual := dag.initialBindings.toList.map fun b => s!"{b.name}: {b.type.toPlainText}"
  assertEqual "given pane bindings" actual expected

/-- Assert the number of initial bindings. -/
def assertGivenCount (dag : CompleteFunctionalDag) (count : Nat) : IO Unit :=
  assertEqual "initial binding count" dag.initialBindings.size count

/-- Assert a specific initial binding at an index. -/
def assertInitialBinding (dag : CompleteFunctionalDag) (idx : Nat) (name type : String) : IO Unit := do
  if h : idx < dag.initialBindings.size then
    let binding := dag.initialBindings[idx]
    assertEqual s!"initial binding {idx} name" binding.name name
    assertEqual s!"initial binding {idx} type" binding.type.toPlainText type
  else
    throw <| IO.userError s!"Initial binding index {idx} out of bounds (size: {dag.initialBindings.size})"

/-! ## Node Title Assertions (Expression Text) -/

/-- Assert the exact expression text for a node. -/
def assertNodeTitle (dag : CompleteFunctionalDag) (nodeId : Nat) (expected : String) : IO Unit := do
  match dag.nodes.find? (·.id == nodeId) with
  | some node => assertEqual s!"node {nodeId} title" node.expression.toPlainText expected
  | none => throw <| IO.userError s!"Node {nodeId} not found"

/-- Assert that a node's expression contains a substring. -/
def assertNodeTitleContains (dag : CompleteFunctionalDag) (nodeId : Nat) (substring : String) : IO Unit := do
  match dag.nodes.find? (·.id == nodeId) with
  | some node =>
    let text := node.expression.toPlainText
    assertTrue s!"node {nodeId} title contains '{substring}'" (containsSubstring text substring)
  | none => throw <| IO.userError s!"Node {nodeId} not found"

/-! ## Node New Bindings Assertions (Variables Introduced at This Step) -/

/-- Assert the new bindings introduced at a node as "name: type" strings. -/
def assertNodeNewBindings (dag : CompleteFunctionalDag) (nodeId : Nat) (expected : List String) : IO Unit := do
  match dag.nodes.find? (·.id == nodeId) with
  | some node =>
    let newBindings := node.newBindingIndices.toList.filterMap fun idx =>
      if h : idx < node.bindingsAfter.size then
        let b := node.bindingsAfter[idx]
        some s!"{b.name}: {b.type.toPlainText}"
      else none
    assertEqual s!"node {nodeId} new bindings" newBindings expected
  | none => throw <| IO.userError s!"Node {nodeId} not found"

/-- Assert all bindings after a node as "name: type" strings. -/
def assertNodeBindingsAfter (dag : CompleteFunctionalDag) (nodeId : Nat) (expected : List String) : IO Unit := do
  match dag.nodes.find? (·.id == nodeId) with
  | some node =>
    let actual := node.bindingsAfter.toList.map fun b => s!"{b.name}: {b.type.toPlainText}"
    assertEqual s!"node {nodeId} bindings after" actual expected
  | none => throw <| IO.userError s!"Node {nodeId} not found"

/-- Assert the raw newBindingIndices array for a node. -/
def assertNewBindingIndices (dag : CompleteFunctionalDag) (nodeId : Nat) (expected : Array Nat) : IO Unit := do
  match dag.nodes.find? (·.id == nodeId) with
  | some node => assertEqual s!"node {nodeId} new binding indices" node.newBindingIndices expected
  | none => throw <| IO.userError s!"Node {nodeId} not found"

/-! ## Node Expected Type Assertions (Goal-like "⊢ Type") -/

/-- Assert the expected type for a node. -/
def assertNodeExpectedType (dag : CompleteFunctionalDag) (nodeId : Nat) (expected : String) : IO Unit := do
  match dag.nodes.find? (·.id == nodeId) with
  | some node =>
    match node.expectedType with
    | some t => assertEqual s!"node {nodeId} expected type" t.toPlainText expected
    | none => throw <| IO.userError s!"Node {nodeId} has no expected type"
  | none => throw <| IO.userError s!"Node {nodeId} not found"

/-- Assert that a node has no expected type. -/
def assertNodeNoExpectedType (dag : CompleteFunctionalDag) (nodeId : Nat) : IO Unit := do
  match dag.nodes.find? (·.id == nodeId) with
  | some node => assertNone s!"node {nodeId} has no expected type" node.expectedType
  | none => throw <| IO.userError s!"Node {nodeId} not found"

/-! ## Definition Pane Assertions -/

/-- Assert the definition type signature. -/
def assertDefinitionPane (dag : CompleteFunctionalDag) (expected : String) : IO Unit := do
  match dag.definitionType with
  | some t => assertEqual "definition type" t.toPlainText expected
  | none => throw <| IO.userError "No definition type"

/-- Assert the definition name. -/
def assertDefinitionName (dag : CompleteFunctionalDag) (expected : String) : IO Unit := do
  assertEqual "definition name" dag.definitionName (some expected)

/-! ## Tree Structure Assertions -/

/-- Assert the complete tree structure as (id, parent, children) tuples. -/
def assertTreeStructure (dag : CompleteFunctionalDag)
    (expected : List (Nat × Option Nat × List Nat)) : IO Unit := do
  let actual := dag.nodes.toList.map fun n => (n.id, n.parent, n.children.toList)
  assertEqual "tree structure" actual expected

/-- Assert a node's parent. -/
def assertNodeParent (dag : CompleteFunctionalDag) (nodeId : Nat) (parent : Option Nat) : IO Unit := do
  match dag.nodes.find? (·.id == nodeId) with
  | some node => assertEqual s!"node {nodeId} parent" node.parent parent
  | none => throw <| IO.userError s!"Node {nodeId} not found"

/-- Assert a node's children. -/
def assertNodeChildren (dag : CompleteFunctionalDag) (nodeId : Nat) (children : List Nat) : IO Unit := do
  match dag.nodes.find? (·.id == nodeId) with
  | some node => assertEqual s!"node {nodeId} children" node.children.toList children
  | none => throw <| IO.userError s!"Node {nodeId} not found"

/-- Assert the root node ID. -/
def assertRootNode (dag : CompleteFunctionalDag) (expected : Option Nat) : IO Unit :=
  assertEqual "root node" dag.rootNodeId expected

/-- Assert a node's depth in the tree. -/
def assertNodeDepth (dag : CompleteFunctionalDag) (nodeId : Nat) (expected : Nat) : IO Unit := do
  match dag.nodes.find? (·.id == nodeId) with
  | some node => assertEqual s!"node {nodeId} depth" node.depth expected
  | none => throw <| IO.userError s!"Node {nodeId} not found"

/-! ## Binding Kind Assertions -/

/-- Convert BindingKind to a string for error messages. -/
def bindingKindToString : BindingKind → String
  | .letBind => "letBind"
  | .funParam => "funParam"
  | .matchVar => "matchVar"
  | .forVar => "forVar"

/-- Assert the binding kind of a LocalBinding. -/
def assertBindingKind (binding : LocalBinding) (expected : BindingKind) : IO Unit :=
  assertTrue s!"binding '{binding.name}' has kind {bindingKindToString expected}" (binding.bindingKind == expected)

/-- Assert that a node has a let-binding with the given name. -/
def assertNodeHasLetBinding (dag : CompleteFunctionalDag) (nodeId : Nat) (name : String) : IO Unit := do
  match dag.nodes.find? (·.id == nodeId) with
  | some node =>
    let letBindings := node.newBindingIndices.toList.filterMap fun idx =>
      if h : idx < node.bindingsAfter.size then
        let b := node.bindingsAfter[idx]
        if b.bindingKind == .letBind then some b.name else none
      else none
    assertTrue s!"node {nodeId} has let binding '{name}'" (letBindings.contains name)
  | none => throw <| IO.userError s!"Node {nodeId} not found"

/-- Assert that a node has a match variable binding with the given name. -/
def assertNodeHasMatchVar (dag : CompleteFunctionalDag) (nodeId : Nat) (name : String) : IO Unit := do
  match dag.nodes.find? (·.id == nodeId) with
  | some node =>
    let matchVars := node.newBindingIndices.toList.filterMap fun idx =>
      if h : idx < node.bindingsAfter.size then
        let b := node.bindingsAfter[idx]
        if b.bindingKind == .matchVar then some b.name else none
      else none
    assertTrue s!"node {nodeId} has match var '{name}'" (matchVars.contains name)
  | none => throw <| IO.userError s!"Node {nodeId} not found"

/-! ## Node Count Assertions -/

/-- Assert the total number of nodes. -/
def assertNodeCount (dag : CompleteFunctionalDag) (expected : Nat) : IO Unit :=
  assertEqual "node count" dag.nodes.size expected

/-- Assert there are no orphan nodes. -/
def assertNoOrphans (dag : CompleteFunctionalDag) : IO Unit :=
  assertEqual "orphan count" dag.orphans.size 0

end Tests.Unit.FunctionalDagAssertions
