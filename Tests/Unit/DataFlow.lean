import Lean
import LeanPrism
import LeanPrism.Generator
import Tests.Assertions

namespace Tests.Unit.DataFlow

open Lean
open LeanPrism LeanPrism.Generator
open Tests.Assertions

/-! ## Test Harness for DataFlow Generator

This module tests the full code path from elaboration to DAG generation,
matching what the `print-json` CLI tool does.
-/

/-! ## Test Assertions -/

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

/-- Test 1: Insert function with match + if-then-else -/
def testInsertFunction : IO Unit := do
  let code := "import Init
def insert (x : Nat) : List Nat -> List Nat
  | [] => [x]
  | y :: ys => if x <= y then x :: y :: ys else y :: insert x ys
"
  let dag ← assertElaboratesAndProducesDag "insert function (match + if-then-else)" code 3 15
  dag.assertNotEmpty "DAG not empty"
  dag.assertValidParentRefs "valid parent refs"
  dag.assertNoDebruijnIndices "no de Bruijn indices"
  dag.assertMinNodeCount "sufficient nodes for if-then-else structure" 2

/-- Test 2: Simple let binding -/
def testSimpleLetBinding : IO Unit := do
  let code := "import Init
def compute (a b : Nat) : Nat :=
  let x := a + b
  let y := x * 2
  y + 1
"
  let dag ← assertElaboratesAndProducesDag "simple let binding" code 4 5
  dag.assertNotEmpty "DAG not empty"
  dag.assertValidParentRefs "valid parent refs"
  dag.assertNoDebruijnIndices "no de Bruijn indices"
  dag.assertMinNodeCount "has binding nodes" 2

/-- Test 3: Lambda with let binding -/
def testLambdaWithLet : IO Unit := do
  let code := "import Init
def withLambda : Nat -> Nat := fun x =>
  let y := x + 1
  y * 2
"
  let dag ← assertElaboratesAndProducesDag "lambda with let binding" code 3 5
  dag.assertNotEmpty "DAG not empty"
  dag.assertValidParentRefs "valid parent refs"
  dag.assertNoDebruijnIndices "no de Bruijn indices"

/-- Test 4: Monadic do-block -/
def testMonadicDoBlock : IO Unit := do
  let code := "import Init
def computation (a : Nat) : Option Nat := do
  let x <- some a
  let y <- some (x + 1)
  pure y
"
  let dag ← assertElaboratesAndProducesDag "monadic do-block" code 3 5
  dag.assertNotEmpty "DAG not empty"
  dag.assertValidParentRefs "valid parent refs"
  dag.assertNoDebruijnIndices "no de Bruijn indices"
  dag.assertMinNodeCount "has monadic bind nodes" 2

/-- Test 5: Match expression -/
def testMatchExpression : IO Unit := do
  let code := "import Init
def isZero (n : Nat) : Bool :=
  match n with
  | 0 => true
  | _ + 1 => false
"
  let dag ← assertElaboratesAndProducesDag "match expression" code 2 3
  dag.assertNotEmpty "DAG not empty"
  dag.assertValidParentRefs "valid parent refs"
  dag.assertNoDebruijnIndices "no de Bruijn indices"

/-! ## Test Runner -/

def runTests : IO Unit := do
  printSection "DataFlow Tests"

  testInsertFunction
  testSimpleLetBinding
  testLambdaWithLet
  testMonadicDoBlock
  testMatchExpression

  IO.println "\n  All DataFlow tests passed"

end Tests.Unit.DataFlow
