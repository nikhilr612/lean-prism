import Lean
import LeanDag
import Tests.Harness
import Tests.Unit.FunctionalDagAssertions

namespace Tests.Unit.FunctionalDagUI

open Lean LeanDag Tests.Harness Tests.Unit.FunctionalDagAssertions

/-! ## FunctionalDag UI Structure Tests

These tests verify that `CompleteFunctionalDag` structures map correctly to expected
TUI rendering. Each test includes an ASCII diagram showing the expected appearance.
-/

/-!
### Test 1: Simple Addition

```
┌─────────────────────────────────┐
│ Given: x: Nat, y: Nat           │
├─────────────────────────────────┤
│ ╔═══════════════════════════════╗
│ ║ x + y                         ║
│ ║ ⊢ Nat                         ║
│ ╚═══════════════════════════════╝
├─────────────────────────────────┤
│ Definition ⊢ Nat → Nat → Nat    │
└─────────────────────────────────┘
```
-/
def testSimpleAddition : IO Unit := do
  printSubsection "Simple Addition"

  let xBinding : LocalBinding := {
    name := "x"
    type := .plain "Nat"
    bindingKind := .funParam
    id := "x1"
  }
  let yBinding : LocalBinding := {
    name := "y"
    type := .plain "Nat"
    bindingKind := .funParam
    id := "y1"
  }

  let dag : CompleteFunctionalDag := {
    nodes := #[{
      id := 0
      expression := .plain "x + y"
      bindingsBefore := #[]
      bindingsAfter := #[xBinding, yBinding]
      newBindingIndices := #[]
      expectedType := some (.plain "Nat")
      position := ⟨3, 4⟩
    }]
    rootNodeId := some 0
    currentNodeId := some 0
    initialBindings := #[xBinding, yBinding]
    definitionName := some "add"
    definitionType := some (.plain "Nat → Nat → Nat")
  }

  assertGivenPane dag ["x: Nat", "y: Nat"]
  assertNodeTitle dag 0 "x + y"
  assertNodeNewBindings dag 0 []
  assertNodeExpectedType dag 0 "Nat"
  assertDefinitionPane dag "Nat → Nat → Nat"
  assertTreeStructure dag [(0, none, [])]
  assertNoOrphans dag

/-!
### Test 2: Let Binding Chain

```
┌─────────────────────────────────┐
│ Given: x: Nat, y: Nat           │
├─────────────────────────────────┤
│ ╔═══════════════════════════════╗
│ ║ let a := x + 1; ...           ║
│ ║ a: Nat                        ║
│ ║ ⊢ Nat                         ║
│ ╚═══════════════════════════════╝
│         │                       │
│         ▼                       │
│ ╔═══════════════════════════════╗
│ ║ let b := a + y; b             ║
│ ║ b: Nat                        ║
│ ║ ⊢ Nat                         ║
│ ╚═══════════════════════════════╝
│         │                       │
│         ▼                       │
│ ╔═══════════════════════════════╗
│ ║ b                             ║
│ ║ ⊢ Nat                         ║
│ ╚═══════════════════════════════╝
├─────────────────────────────────┤
│ Definition ⊢ Nat → Nat → Nat    │
└─────────────────────────────────┘
```
-/
def testLetBindingChain : IO Unit := do
  printSubsection "Let Binding Chain"

  let xBinding : LocalBinding := {
    name := "x", type := .plain "Nat", bindingKind := .funParam, id := "x1"
  }
  let yBinding : LocalBinding := {
    name := "y", type := .plain "Nat", bindingKind := .funParam, id := "y1"
  }
  let aBinding : LocalBinding := {
    name := "a", type := .plain "Nat", bindingKind := .letBind, id := "a1",
    value := some (.plain "x + 1")
  }
  let bBinding : LocalBinding := {
    name := "b", type := .plain "Nat", bindingKind := .letBind, id := "b1",
    value := some (.plain "a + y")
  }

  let dag : CompleteFunctionalDag := {
    nodes := #[
      { id := 0
        expression := .plain "let a := x + 1\nlet b := a + y\nb"
        bindingsBefore := #[xBinding, yBinding]
        bindingsAfter := #[xBinding, yBinding, aBinding]
        newBindingIndices := #[2]
        expectedType := some (.plain "Nat")
        position := ⟨3, 2⟩
        children := #[1]
        depth := 0 },
      { id := 1
        expression := .plain "let b := a + y\nb"
        bindingsBefore := #[xBinding, yBinding, aBinding]
        bindingsAfter := #[xBinding, yBinding, aBinding, bBinding]
        newBindingIndices := #[3]
        expectedType := some (.plain "Nat")
        position := ⟨4, 2⟩
        parent := some 0
        children := #[2]
        depth := 1 },
      { id := 2
        expression := .plain "b"
        bindingsBefore := #[xBinding, yBinding, aBinding, bBinding]
        bindingsAfter := #[xBinding, yBinding, aBinding, bBinding]
        newBindingIndices := #[]
        expectedType := some (.plain "Nat")
        position := ⟨5, 2⟩
        parent := some 1
        depth := 2 }
    ]
    rootNodeId := some 0
    initialBindings := #[xBinding, yBinding]
    definitionName := some "compute"
    definitionType := some (.plain "Nat → Nat → Nat")
  }

  assertGivenPane dag ["x: Nat", "y: Nat"]

  assertNodeTitle dag 0 "let a := x + 1\nlet b := a + y\nb"
  assertNodeNewBindings dag 0 ["a: Nat"]
  assertNodeDepth dag 0 0

  assertNodeTitle dag 1 "let b := a + y\nb"
  assertNodeNewBindings dag 1 ["b: Nat"]
  assertNodeDepth dag 1 1

  assertNodeTitle dag 2 "b"
  assertNodeNewBindings dag 2 []
  assertNodeDepth dag 2 2

  assertTreeStructure dag [
    (0, none, [1]),
    (1, some 0, [2]),
    (2, some 1, [])
  ]
  assertNoOrphans dag

/-!
### Test 3: Branching (Pattern Match)

```
┌─────────────────────────────────────────┐
│ Given: n: Nat                           │
├─────────────────────────────────────────┤
│      ╔═══════════════════════════════╗  │
│      ║ match n with ...              ║  │
│      ║ ⊢ Nat                         ║  │
│      ╚═══════════════════════════════╝  │
│              /        \                 │
│             ▼          ▼                │
│  ╔════════════════╗  ╔════════════════╗ │
│  ║ 0              ║  ║ m + 1          ║ │
│  ║ ⊢ Nat          ║  ║ m: Nat         ║ │
│  ╚════════════════╝  ║ ⊢ Nat          ║ │
│                      ╚════════════════╝ │
├─────────────────────────────────────────┤
│ Definition ⊢ Nat → Nat                  │
└─────────────────────────────────────────┘
```
-/
def testBranchingMatch : IO Unit := do
  printSubsection "Branching Pattern Match"

  let nBinding : LocalBinding := {
    name := "n", type := .plain "Nat", bindingKind := .funParam, id := "n1"
  }
  let mBinding : LocalBinding := {
    name := "m", type := .plain "Nat", bindingKind := .matchVar, id := "m1"
  }

  let dag : CompleteFunctionalDag := {
    nodes := #[
      { id := 0
        expression := .plain "match n with\n| 0 => 0\n| m + 1 => m + 1"
        bindingsBefore := #[nBinding]
        bindingsAfter := #[nBinding]
        newBindingIndices := #[]
        expectedType := some (.plain "Nat")
        position := ⟨3, 2⟩
        children := #[1, 2]
        depth := 0 },
      { id := 1
        expression := .plain "0"
        bindingsBefore := #[nBinding]
        bindingsAfter := #[nBinding]
        newBindingIndices := #[]
        expectedType := some (.plain "Nat")
        position := ⟨4, 9⟩
        parent := some 0
        depth := 1 },
      { id := 2
        expression := .plain "m + 1"
        bindingsBefore := #[nBinding]
        bindingsAfter := #[nBinding, mBinding]
        newBindingIndices := #[1]
        expectedType := some (.plain "Nat")
        position := ⟨5, 13⟩
        parent := some 0
        depth := 1 }
    ]
    rootNodeId := some 0
    initialBindings := #[nBinding]
    definitionName := some "double"
    definitionType := some (.plain "Nat → Nat")
  }

  assertGivenPane dag ["n: Nat"]
  assertTreeStructure dag [
    (0, none, [1, 2]),
    (1, some 0, []),
    (2, some 0, [])
  ]
  assertNodeNewBindings dag 2 ["m: Nat"]
  assertBindingKind mBinding .matchVar
  assertNodeHasMatchVar dag 2 "m"
  assertNoOrphans dag

/-!
### Test 4: Lambda Abstraction

```
┌─────────────────────────────────┐
│ Given: (none)                   │
├─────────────────────────────────┤
│ ╔═══════════════════════════════╗
│ ║ fun x => x + 1                ║
│ ║ x: Nat                        ║
│ ║ ⊢ Nat → Nat                   ║
│ ╚═══════════════════════════════╝
├─────────────────────────────────┤
│ Definition ⊢ Nat → Nat          │
└─────────────────────────────────┘
```
-/
def testLambdaAbstraction : IO Unit := do
  printSubsection "Lambda Abstraction"

  let xBinding : LocalBinding := {
    name := "x", type := .plain "Nat", bindingKind := .funParam, id := "x1"
  }

  let dag : CompleteFunctionalDag := {
    nodes := #[{
      id := 0
      expression := .plain "fun x => x + 1"
      bindingsBefore := #[]
      bindingsAfter := #[xBinding]
      newBindingIndices := #[0]
      expectedType := some (.plain "Nat → Nat")
      position := ⟨3, 2⟩
    }]
    rootNodeId := some 0
    initialBindings := #[]
    definitionName := some "increment"
    definitionType := some (.plain "Nat → Nat")
  }

  assertGivenPane dag []
  assertGivenCount dag 0
  assertNodeTitle dag 0 "fun x => x + 1"
  assertNodeNewBindings dag 0 ["x: Nat"]
  assertNodeExpectedType dag 0 "Nat → Nat"
  assertTreeStructure dag [(0, none, [])]

/-!
### Test 5: Implicit and Instance Parameters

```
┌─────────────────────────────────────────┐
│ Given: x: α                             │
│ (hidden: α: Type, inst: Add α)          │
├─────────────────────────────────────────┤
│ ╔═══════════════════════════════════════╗
│ ║ x + x                                 ║
│ ║ ⊢ α                                   ║
│ ╚═══════════════════════════════════════╝
├─────────────────────────────────────────┤
│ Definition ⊢ {α : Type} → [Add α] → α → α
└─────────────────────────────────────────┘
```
-/
def testImplicitInstanceParameters : IO Unit := do
  printSubsection "Implicit and Instance Parameters"

  let alphaBinding : LocalBinding := {
    name := "α", type := .plain "Type", bindingKind := .funParam, id := "α1",
    isImplicit := true
  }
  let instBinding : LocalBinding := {
    name := "inst", type := .plain "Add α", bindingKind := .funParam, id := "inst1",
    isInstance := true
  }
  let xBinding : LocalBinding := {
    name := "x", type := .plain "α", bindingKind := .funParam, id := "x1"
  }

  let dag : CompleteFunctionalDag := {
    nodes := #[{
      id := 0
      expression := .plain "x + x"
      bindingsBefore := #[]
      bindingsAfter := #[alphaBinding, instBinding, xBinding]
      newBindingIndices := #[]
      expectedType := some (.plain "α")
      position := ⟨3, 4⟩
    }]
    rootNodeId := some 0
    initialBindings := #[alphaBinding, instBinding, xBinding]
    definitionName := some "double"
    definitionType := some (.plain "{α : Type} → [Add α] → α → α")
  }

  -- The Given pane shows all bindings; TUI may filter by isImplicit/isInstance
  assertGivenPane dag ["α: Type", "inst: Add α", "x: α"]
  assertTrue "α is implicit" dag.initialBindings[0]!.isImplicit
  assertTrue "inst is instance" dag.initialBindings[1]!.isInstance
  assertTrue "x is explicit" (!dag.initialBindings[2]!.isImplicit && !dag.initialBindings[2]!.isInstance)
  assertNodeExpectedType dag 0 "α"

/-!
### Test 6: Nested Let-in-Lambda

```
┌─────────────────────────────────────────┐
│ Given: (none)                           │
├─────────────────────────────────────────┤
│ ╔═══════════════════════════════════════╗
│ ║ fun x => let y := x * 2; y + 1        ║
│ ║ x: Nat                                ║
│ ║ ⊢ Nat → Nat                           ║
│ ╚═══════════════════════════════════════╝
│         │                               │
│         ▼                               │
│ ╔═══════════════════════════════════════╗
│ ║ let y := x * 2; y + 1                 ║
│ ║ y: Nat                                ║
│ ║ ⊢ Nat                                 ║
│ ╚═══════════════════════════════════════╝
│         │                               │
│         ▼                               │
│ ╔═══════════════════════════════════════╗
│ ║ y + 1                                 ║
│ ║ ⊢ Nat                                 ║
│ ╚═══════════════════════════════════════╝
├─────────────────────────────────────────┤
│ Definition ⊢ Nat → Nat                  │
└─────────────────────────────────────────┘
```
-/
def testNestedLetInLambda : IO Unit := do
  printSubsection "Nested Let-in-Lambda"

  let xBinding : LocalBinding := {
    name := "x", type := .plain "Nat", bindingKind := .funParam, id := "x1"
  }
  let yBinding : LocalBinding := {
    name := "y", type := .plain "Nat", bindingKind := .letBind, id := "y1",
    value := some (.plain "x * 2")
  }

  let dag : CompleteFunctionalDag := {
    nodes := #[
      { id := 0
        expression := .plain "fun x => let y := x * 2\ny + 1"
        bindingsBefore := #[]
        bindingsAfter := #[xBinding]
        newBindingIndices := #[0]
        expectedType := some (.plain "Nat → Nat")
        position := ⟨3, 2⟩
        children := #[1]
        depth := 0 },
      { id := 1
        expression := .plain "let y := x * 2\ny + 1"
        bindingsBefore := #[xBinding]
        bindingsAfter := #[xBinding, yBinding]
        newBindingIndices := #[1]
        expectedType := some (.plain "Nat")
        position := ⟨3, 12⟩
        parent := some 0
        children := #[2]
        depth := 1 },
      { id := 2
        expression := .plain "y + 1"
        bindingsBefore := #[xBinding, yBinding]
        bindingsAfter := #[xBinding, yBinding]
        newBindingIndices := #[]
        expectedType := some (.plain "Nat")
        position := ⟨4, 2⟩
        parent := some 1
        depth := 2 }
    ]
    rootNodeId := some 0
    initialBindings := #[]
    definitionName := some "transform"
    definitionType := some (.plain "Nat → Nat")
  }

  assertGivenPane dag []
  assertNodeNewBindings dag 0 ["x: Nat"]
  assertNodeHasLetBinding dag 1 "y"
  assertNodeDepth dag 0 0
  assertNodeDepth dag 1 1
  assertNodeDepth dag 2 2
  assertTreeStructure dag [
    (0, none, [1]),
    (1, some 0, [2]),
    (2, some 1, [])
  ]

/-!
### Test 7: Empty DAG (No Nodes)

```
┌─────────────────────────────────┐
│ Given: (none)                   │
├─────────────────────────────────┤
│ (empty - no nodes)              │
├─────────────────────────────────┤
│ Definition: (none)              │
└─────────────────────────────────┘
```
-/
def testEmptyDag : IO Unit := do
  printSubsection "Empty DAG"

  let dag : CompleteFunctionalDag := {}

  assertGivenPane dag []
  assertNodeCount dag 0
  assertRootNode dag none
  assertNoOrphans dag

/-!
### Test 8: Deep Chain (5+ Nodes)

```
┌─────────────────────────────────────────┐
│ Given: (none)                           │
├─────────────────────────────────────────┤
│ ╔═══════════════════════════════════════╗
│ ║ let a := 1; ...                       ║ depth 0
│ ╚═══════════════════════════════════════╝
│         │
│         ▼
│ ╔═══════════════════════════════════════╗
│ ║ let b := a + 1; ...                   ║ depth 1
│ ╚═══════════════════════════════════════╝
│         │
│         ▼
│ ╔═══════════════════════════════════════╗
│ ║ let c := b + 1; ...                   ║ depth 2
│ ╚═══════════════════════════════════════╝
│         │
│         ▼
│ ╔═══════════════════════════════════════╗
│ ║ let d := c + 1; ...                   ║ depth 3
│ ╚═══════════════════════════════════════╝
│         │
│         ▼
│ ╔═══════════════════════════════════════╗
│ ║ let e := d + 1; e                     ║ depth 4
│ ╚═══════════════════════════════════════╝
│         │
│         ▼
│ ╔═══════════════════════════════════════╗
│ ║ e                                     ║ depth 5
│ ╚═══════════════════════════════════════╝
├─────────────────────────────────────────┤
│ Definition ⊢ Nat                        │
└─────────────────────────────────────────┘
```
-/
def testDeepChain : IO Unit := do
  printSubsection "Deep Chain (6 Nodes)"

  let mkLetBinding (name : String) (id : String) (value : String) : LocalBinding := {
    name := name, type := .plain "Nat", bindingKind := .letBind, id := id,
    value := some (.plain value)
  }

  let aB := mkLetBinding "a" "a1" "1"
  let bB := mkLetBinding "b" "b1" "a + 1"
  let cB := mkLetBinding "c" "c1" "b + 1"
  let dB := mkLetBinding "d" "d1" "c + 1"
  let eB := mkLetBinding "e" "e1" "d + 1"

  let dag : CompleteFunctionalDag := {
    nodes := #[
      { id := 0, expression := .plain "let a := 1\n...", position := ⟨3, 2⟩,
        bindingsBefore := #[], bindingsAfter := #[aB], newBindingIndices := #[0],
        expectedType := some (.plain "Nat"), children := #[1], depth := 0 },
      { id := 1, expression := .plain "let b := a + 1\n...", position := ⟨4, 2⟩,
        bindingsBefore := #[aB], bindingsAfter := #[aB, bB], newBindingIndices := #[1],
        expectedType := some (.plain "Nat"), parent := some 0, children := #[2], depth := 1 },
      { id := 2, expression := .plain "let c := b + 1\n...", position := ⟨5, 2⟩,
        bindingsBefore := #[aB, bB], bindingsAfter := #[aB, bB, cB], newBindingIndices := #[2],
        expectedType := some (.plain "Nat"), parent := some 1, children := #[3], depth := 2 },
      { id := 3, expression := .plain "let d := c + 1\n...", position := ⟨6, 2⟩,
        bindingsBefore := #[aB, bB, cB], bindingsAfter := #[aB, bB, cB, dB], newBindingIndices := #[3],
        expectedType := some (.plain "Nat"), parent := some 2, children := #[4], depth := 3 },
      { id := 4, expression := .plain "let e := d + 1\ne", position := ⟨7, 2⟩,
        bindingsBefore := #[aB, bB, cB, dB], bindingsAfter := #[aB, bB, cB, dB, eB], newBindingIndices := #[4],
        expectedType := some (.plain "Nat"), parent := some 3, children := #[5], depth := 4 },
      { id := 5, expression := .plain "e", position := ⟨8, 2⟩,
        bindingsBefore := #[aB, bB, cB, dB, eB], bindingsAfter := #[aB, bB, cB, dB, eB], newBindingIndices := #[],
        expectedType := some (.plain "Nat"), parent := some 4, depth := 5 }
    ]
    rootNodeId := some 0
    initialBindings := #[]
    definitionName := some "deepChain"
    definitionType := some (.plain "Nat")
  }

  assertNodeCount dag 6
  assertNodeDepth dag 0 0
  assertNodeDepth dag 1 1
  assertNodeDepth dag 2 2
  assertNodeDepth dag 3 3
  assertNodeDepth dag 4 4
  assertNodeDepth dag 5 5

  -- Verify linear chain structure
  for i in [0:5] do
    assertNodeChildren dag i [i + 1]
    assertNodeParent dag (i + 1) (some i)

  assertNodeChildren dag 5 []
  assertNoOrphans dag

/-!
### Test 9: Function with No Expected Type on Intermediate Node

```
┌─────────────────────────────────────────┐
│ Given: x: Nat                           │
├─────────────────────────────────────────┤
│ ╔═══════════════════════════════════════╗
│ ║ dbgTrace "debug" (fun _ => x)         ║
│ ║ (no expected type)                    ║
│ ╚═══════════════════════════════════════╝
├─────────────────────────────────────────┤
│ Definition ⊢ Nat → Nat                  │
└─────────────────────────────────────────┘
```
-/
def testNoExpectedType : IO Unit := do
  printSubsection "No Expected Type on Node"

  let xBinding : LocalBinding := {
    name := "x", type := .plain "Nat", bindingKind := .funParam, id := "x1"
  }

  let dag : CompleteFunctionalDag := {
    nodes := #[{
      id := 0
      expression := .plain "dbgTrace \"debug\" (fun _ => x)"
      bindingsBefore := #[]
      bindingsAfter := #[xBinding]
      newBindingIndices := #[]
      expectedType := none  -- Some intermediate expressions may not have expected types
      position := ⟨3, 4⟩
    }]
    rootNodeId := some 0
    initialBindings := #[xBinding]
    definitionName := some "debugFn"
    definitionType := some (.plain "Nat → Nat")
  }

  assertNodeNoExpectedType dag 0
  assertGivenPane dag ["x: Nat"]

/-!
### Test 10: Multiple Branches with Different Binding Counts

```
┌─────────────────────────────────────────────────┐
│ Given: opt: Option Nat                          │
├─────────────────────────────────────────────────┤
│      ╔═══════════════════════════════════════╗  │
│      ║ match opt with ...                    ║  │
│      ╚═══════════════════════════════════════╝  │
│              /              \                   │
│             ▼                ▼                  │
│  ╔══════════════════╗  ╔══════════════════════╗│
│  ║ none => 0        ║  ║ some x => x + 1      ║│
│  ║ (no new bindings)║  ║ x: Nat               ║│
│  ╚══════════════════╝  ╚══════════════════════╝│
├─────────────────────────────────────────────────┤
│ Definition ⊢ Option Nat → Nat                   │
└─────────────────────────────────────────────────┘
```
-/
def testMultipleBranchesWithDifferentBindings : IO Unit := do
  printSubsection "Multiple Branches with Different Bindings"

  let optBinding : LocalBinding := {
    name := "opt", type := .plain "Option Nat", bindingKind := .funParam, id := "opt1"
  }
  let xBinding : LocalBinding := {
    name := "x", type := .plain "Nat", bindingKind := .matchVar, id := "x1"
  }

  let dag : CompleteFunctionalDag := {
    nodes := #[
      { id := 0
        expression := .plain "match opt with\n| none => 0\n| some x => x + 1"
        bindingsBefore := #[optBinding]
        bindingsAfter := #[optBinding]
        newBindingIndices := #[]
        expectedType := some (.plain "Nat")
        position := ⟨3, 2⟩
        children := #[1, 2]
        depth := 0 },
      { id := 1
        expression := .plain "0"
        bindingsBefore := #[optBinding]
        bindingsAfter := #[optBinding]
        newBindingIndices := #[]
        expectedType := some (.plain "Nat")
        position := ⟨4, 14⟩
        parent := some 0
        depth := 1 },
      { id := 2
        expression := .plain "x + 1"
        bindingsBefore := #[optBinding]
        bindingsAfter := #[optBinding, xBinding]
        newBindingIndices := #[1]
        expectedType := some (.plain "Nat")
        position := ⟨5, 18⟩
        parent := some 0
        depth := 1 }
    ]
    rootNodeId := some 0
    initialBindings := #[optBinding]
    definitionName := some "optionToNat"
    definitionType := some (.plain "Option Nat → Nat")
  }

  -- Branch 1 (none case) has no new bindings
  assertNodeNewBindings dag 1 []
  -- Branch 2 (some case) introduces x
  assertNodeNewBindings dag 2 ["x: Nat"]
  assertNodeHasMatchVar dag 2 "x"

  -- Both branches are children of the root
  assertNodeChildren dag 0 [1, 2]
  -- Both branches have the same depth
  assertNodeDepth dag 1 1
  assertNodeDepth dag 2 1

/-! ## Test Runner -/

def runTests : IO Unit := do
  printSection "FunctionalDag UI Structure Tests"

  testSimpleAddition
  testLetBindingChain
  testBranchingMatch
  testLambdaAbstraction
  testImplicitInstanceParameters
  testNestedLetInLambda
  testEmptyDag
  testDeepChain
  testNoExpectedType
  testMultipleBranchesWithDifferentBindings

  IO.println "\n  ✓ FunctionalDag UI structure tests passed"

end Tests.Unit.FunctionalDagUI
