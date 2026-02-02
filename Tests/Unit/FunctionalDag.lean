import Lean
import LeanDag
import Tests.Harness

namespace Tests.Unit.FunctionalDag

open Lean LeanDag Tests.Harness

/-! ## FunctionalDag Structure Tests -/

/-- Test: Empty functional DAG. -/
def testEmptyFunctionalDag : IO Unit := do
  IO.println "\n  [Empty Functional DAG]"
  let dag : CompleteFunctionalDag := {}

  assertEqual "no nodes" dag.nodes.size 0
  assertTrue "no root" dag.rootNodeId.isNone
  assertEqual "no orphans" dag.orphans.size 0
  assertEqual "no initial bindings" dag.initialBindings.size 0

/-- Test: Single node functional DAG (simple expression). -/
def testSingleNodeDag : IO Unit := do
  IO.println "\n  [Single Node DAG]"

  let node : FunctionalDagNode := {
    id := 0
    expression := .plain "x + 1"
    bindingsBefore := #[]
    bindingsAfter := #[{ name := "x", type := .plain "Nat", bindingKind := .funParam, id := "x1" }]
    newBindingIndices := #[0]
    expectedType := some (.plain "Nat")
    position := ⟨5, 4⟩
  }

  let dag : CompleteFunctionalDag := {
    nodes := #[node]
    rootNodeId := some 0
    currentNodeId := some 0
    initialBindings := #[{ name := "x", type := .plain "Nat", bindingKind := .funParam, id := "x1" }]
    definitionName := some "addOne"
    definitionType := some (.plain "Nat → Nat")
  }

  assertEqual "one node" dag.nodes.size 1
  assertEqual "root is 0" dag.rootNodeId (some 0)
  assertEqual "definition name" dag.definitionName (some "addOne")
  assertEqual "one initial binding" dag.initialBindings.size 1

/-- Test: Linear let-binding chain. -/
def testLetBindingChain : IO Unit := do
  IO.println "\n  [Let-Binding Chain]"

  -- Simulates: let a := 1; let b := a + 1; b
  let nodes : Array FunctionalDagNode := #[
    { id := 0
      expression := .plain "let a := 1\nlet b := a + 1\nb"
      bindingsBefore := #[]
      bindingsAfter := #[{ name := "a", type := .plain "Nat", bindingKind := .letBind, id := "a1" }]
      newBindingIndices := #[0]
      expectedType := some (.plain "Nat")
      position := ⟨3, 2⟩
      children := #[1]
      depth := 0 },
    { id := 1
      expression := .plain "let b := a + 1\nb"
      bindingsBefore := #[{ name := "a", type := .plain "Nat", bindingKind := .letBind, id := "a1" }]
      bindingsAfter := #[
        { name := "a", type := .plain "Nat", bindingKind := .letBind, id := "a1" },
        { name := "b", type := .plain "Nat", bindingKind := .letBind, id := "b1" }
      ]
      newBindingIndices := #[1]
      expectedType := some (.plain "Nat")
      position := ⟨4, 2⟩
      parent := some 0
      children := #[2]
      depth := 1 },
    { id := 2
      expression := .plain "b"
      bindingsBefore := #[
        { name := "a", type := .plain "Nat", bindingKind := .letBind, id := "a1" },
        { name := "b", type := .plain "Nat", bindingKind := .letBind, id := "b1" }
      ]
      bindingsAfter := #[
        { name := "a", type := .plain "Nat", bindingKind := .letBind, id := "a1" },
        { name := "b", type := .plain "Nat", bindingKind := .letBind, id := "b1" }
      ]
      newBindingIndices := #[]
      expectedType := some (.plain "Nat")
      position := ⟨5, 2⟩
      parent := some 1
      depth := 2 }
  ]

  let dag : CompleteFunctionalDag := {
    nodes := nodes
    rootNodeId := some 0
    initialBindings := #[]
  }

  assertEqual "three nodes" dag.nodes.size 3
  assertEqual "node 0 has child 1" dag.nodes[0]!.children #[1]
  assertEqual "node 1 has child 2" dag.nodes[1]!.children #[2]
  assertEqual "node 0 depth is 0" dag.nodes[0]!.depth 0
  assertEqual "node 1 depth is 1" dag.nodes[1]!.depth 1
  assertEqual "node 2 depth is 2" dag.nodes[2]!.depth 2

/-- Test: Function parameters appear in initialBindings. -/
def testFunctionParameters : IO Unit := do
  IO.println "\n  [Function Parameters in Initial Bindings]"

  -- Simulates: def foo (x : Nat) (y : Nat) : Nat := x + y
  let dag : CompleteFunctionalDag := {
    nodes := #[{
      id := 0
      expression := .plain "x + y"
      bindingsBefore := #[]
      bindingsAfter := #[
        { name := "x", type := .plain "Nat", bindingKind := .funParam, id := "x1" },
        { name := "y", type := .plain "Nat", bindingKind := .funParam, id := "y1" }
      ]
      newBindingIndices := #[]
      expectedType := some (.plain "Nat")
      position := ⟨3, 4⟩
    }]
    rootNodeId := some 0
    initialBindings := #[
      { name := "x", type := .plain "Nat", bindingKind := .funParam, id := "x1" },
      { name := "y", type := .plain "Nat", bindingKind := .funParam, id := "y1" }
    ]
    definitionName := some "foo"
    definitionType := some (.plain "Nat → Nat → Nat")
  }

  assertEqual "two initial bindings" dag.initialBindings.size 2
  assertEqual "first param is x" dag.initialBindings[0]!.name "x"
  assertEqual "second param is y" dag.initialBindings[1]!.name "y"
  assertTrue "x is funParam" (dag.initialBindings[0]!.bindingKind == .funParam)

/-- Test: Lambda abstraction tracking. -/
def testLambdaAbstraction : IO Unit := do
  IO.println "\n  [Lambda Abstraction]"

  -- Simulates: fun x => x + 1
  let node : FunctionalDagNode := {
    id := 0
    expression := .plain "fun x => x + 1"
    bindingsBefore := #[]
    bindingsAfter := #[{ name := "x", type := .plain "Nat", bindingKind := .funParam, id := "x1" }]
    newBindingIndices := #[0]
    expectedType := some (.plain "Nat → Nat")
    position := ⟨3, 2⟩
  }

  let dag : CompleteFunctionalDag := {
    nodes := #[node]
    rootNodeId := some 0
  }

  assertEqual "one new binding" dag.nodes[0]!.newBindingIndices.size 1
  assertEqual "binding is x" dag.nodes[0]!.bindingsAfter[0]!.name "x"

/-- Test: Binding kinds are correctly distinguished. -/
def testBindingKinds : IO Unit := do
  IO.println "\n  [Binding Kind Distinction]"

  let funParamBinding : LocalBinding := {
    name := "x"
    type := .plain "Nat"
    bindingKind := .funParam
    id := "x1"
  }

  let letBinding : LocalBinding := {
    name := "y"
    type := .plain "Nat"
    value := some (.plain "42")
    bindingKind := .letBind
    id := "y1"
  }

  assertTrue "funParam kind" (funParamBinding.bindingKind == .funParam)
  assertTrue "letBind kind" (letBinding.bindingKind == .letBind)
  assertTrue "letBind has value" letBinding.value.isSome
  assertTrue "funParam has no value" funParamBinding.value.isNone

/-- Test: Position tracking for nodes. -/
def testPositionTracking : IO Unit := do
  IO.println "\n  [Position Tracking]"

  let nodes : Array FunctionalDagNode := #[
    { id := 0, expression := .plain "let a := 1", position := ⟨10, 5⟩,
      bindingsBefore := #[], bindingsAfter := #[], newBindingIndices := #[] },
    { id := 1, expression := .plain "let b := 2", position := ⟨11, 5⟩,
      bindingsBefore := #[], bindingsAfter := #[], newBindingIndices := #[], parent := some 0 },
    { id := 2, expression := .plain "a + b", position := ⟨12, 5⟩,
      bindingsBefore := #[], bindingsAfter := #[], newBindingIndices := #[], parent := some 1 }
  ]

  let dag : CompleteFunctionalDag := {
    nodes := nodes
    rootNodeId := some 0
    currentNodeId := some 1  -- Cursor on line 11
  }

  assertEqual "node 0 at line 10" dag.nodes[0]!.position.line 10
  assertEqual "node 1 at line 11" dag.nodes[1]!.position.line 11
  assertEqual "current node is 1" dag.currentNodeId (some 1)

/-- Test: Navigation locations for bindings. -/
def testNavigationLocations : IO Unit := do
  IO.println "\n  [Navigation Locations]"

  let binding : LocalBinding := {
    name := "x"
    type := .plain "Nat"
    bindingKind := .funParam
    id := "x1"
    navigationLocations := some {
      definition := some { uri := "file:///test.lean", position := ⟨5, 10⟩ }
    }
  }

  assertTrue "has navigation" binding.navigationLocations.isSome
  assertEqual "definition uri" binding.navigationLocations.get!.definition.get!.uri "file:///test.lean"
  assertEqual "definition line" binding.navigationLocations.get!.definition.get!.position.line 5

/-- Test: Implicit and instance bindings. -/
def testImplicitAndInstanceBindings : IO Unit := do
  IO.println "\n  [Implicit and Instance Bindings]"

  let implicitBinding : LocalBinding := {
    name := "α"
    type := .plain "Type"
    bindingKind := .funParam
    id := "α1"
    isImplicit := true
  }

  let instanceBinding : LocalBinding := {
    name := "inst"
    type := .plain "Add α"
    bindingKind := .funParam
    id := "inst1"
    isInstance := true
  }

  let explicitBinding : LocalBinding := {
    name := "x"
    type := .plain "α"
    bindingKind := .funParam
    id := "x1"
  }

  assertTrue "α is implicit" implicitBinding.isImplicit
  assertTrue "inst is instance" instanceBinding.isInstance
  assertTrue "x is not implicit" (!explicitBinding.isImplicit)
  assertTrue "x is not instance" (!explicitBinding.isInstance)

/-! ## AnnotatedTextTree Tests -/

/-- Test: Plain text creation. -/
def testPlainText : IO Unit := do
  IO.println "\n  [Plain Text]"

  let text := AnnotatedTextTree.plain "hello"
  assertEqual "plain text content" text.toPlainText "hello"

/-- Test: Text with diff tags. -/
def testDiffTags : IO Unit := do
  IO.println "\n  [Diff Tags]"

  let text := (AnnotatedTextTree.plain "changed").withDiff .wasChanged
  assertEqual "diff text content" text.toPlainText "changed"

/-- Test: Empty text detection. -/
def testEmptyText : IO Unit := do
  IO.println "\n  [Empty Text Detection]"

  let empty := AnnotatedTextTree.plain ""
  let nonEmpty := AnnotatedTextTree.plain "x"

  assertTrue "empty is empty" empty.isEmpty
  assertTrue "non-empty is not empty" (!nonEmpty.isEmpty)

/-! ## Test Runner -/

def runTests : IO Unit := do
  IO.println "\n══════════════════════════════════════════════════════════════"
  IO.println "  FunctionalDag Structure Tests (Unit)"
  IO.println "══════════════════════════════════════════════════════════════"

  testEmptyFunctionalDag
  testSingleNodeDag
  testLetBindingChain
  testFunctionParameters
  testLambdaAbstraction
  testBindingKinds
  testPositionTracking
  testNavigationLocations
  testImplicitAndInstanceBindings
  testPlainText
  testDiffTags
  testEmptyText

  IO.println "\n  ✓ FunctionalDag unit tests passed"

end Tests.Unit.FunctionalDag
