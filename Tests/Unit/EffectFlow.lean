import Lean
import LeanPrism
import LeanPrism.Generator
import Tests.Assertions

namespace Tests.Unit.EffectFlow

open Lean
open LeanPrism LeanPrism.Generator
open Tests.Assertions

/-! ## Test Harness for EffectFlow Generator

This module tests the full code path from elaboration to DAG generation
for effectful monadic code.
-/

def assertElaboratesAndProducesDag (name : String) (code : String) (line col : Nat) : IO GenericDag := do
  IO.println s!"\n  [{name}]"
  match ← elaborateAndComputeDag code line col with
  | .error e =>
    IO.println s!"  ✗ No DAG produced at position ({line}, {col}): {e}"
    throw <| IO.userError s!"Test failed: {name} - {e}"
  | .ok dag =>
    IO.println s!"  ✓ DAG produced with {dag.nodes.size} nodes"
    return dag

/-! ## Test Cases -/

/-- Test 1: Simple Option monad with binds -/
def testOptionMonad : IO Unit := do
  let code := "import Init
def optionComputation (x : Nat) : Option Nat := do
  let a <- some x
  let b <- some (a + 1)
  pure (a + b)
"
  let dag ← assertElaboratesAndProducesDag "Option monad with binds" code 3 5
  dag.assertNotEmpty "DAG not empty"
  dag.assertValidParentRefs "valid parent refs"
  dag.assertNoDebruijnIndices "no de Bruijn indices"
  dag.assertMinNodeCount "has effect nodes" 2

/-- Test 2: StateM with get and set -/
def testStateMonad : IO Unit := do
  let code := "import Init
def stateComputation : StateM Nat Nat := do
  let n <- get
  set (n + 1)
  pure n
"
  let dag ← assertElaboratesAndProducesDag "StateM with get/set" code 3 5
  dag.assertNotEmpty "DAG not empty"
  dag.assertValidParentRefs "valid parent refs"
  dag.assertNoDebruijnIndices "no de Bruijn indices"
  dag.assertMinNodeCount "has state effect nodes" 2

/-- Test 3: IO monad -/
def testIOMonad : IO Unit := do
  let code := "import Init
def ioComputation : IO Unit := do
  let line <- IO.getStdin >>= fun h => h.getLine
  IO.println line
"
  let dag ← assertElaboratesAndProducesDag "IO monad" code 3 5
  dag.assertNotEmpty "DAG not empty"
  dag.assertValidParentRefs "valid parent refs"
  dag.assertNoDebruijnIndices "no de Bruijn indices"

/-- Test 4: Multiple sequential binds -/
def testSequentialBinds : IO Unit := do
  let code := "import Init
def multipleBinds : Option Nat := do
  let a <- some 1
  let b <- some 2
  let c <- some 3
  pure (a + b + c)
"
  let dag ← assertElaboratesAndProducesDag "multiple sequential binds" code 4 5
  dag.assertNotEmpty "DAG not empty"
  dag.assertValidParentRefs "valid parent refs"
  dag.assertNoDebruijnIndices "no de Bruijn indices"
  dag.assertMinNodeCount "has multiple bind nodes" 3

/-- Test 5: Nested do-blocks -/
def testNestedDoBlocks : IO Unit := do
  let code := "import Init
def nestedDo : Option Nat := do
  let x <- some 1
  let y <- do
    let a <- some 2
    pure (a + 1)
  pure (x + y)
"
  let dag ← assertElaboratesAndProducesDag "nested do-blocks" code 3 5
  dag.assertNotEmpty "DAG not empty"
  dag.assertValidParentRefs "valid parent refs"
  dag.assertNoDebruijnIndices "no de Bruijn indices"

/-! ## Test Runner -/

def runTests : IO Unit := do
  printSection "EffectFlow Tests"

  testOptionMonad
  testStateMonad
  testIOMonad
  testSequentialBinds
  testNestedDoBlocks

  IO.println "\n  All EffectFlow tests passed"

end Tests.Unit.EffectFlow
