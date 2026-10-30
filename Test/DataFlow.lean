import Lean
import LeanPrism
import LeanPrism.Generator
import Test.Assertions

namespace Test.DataFlow

open Lean
open LeanPrism LeanPrism.Generator
open Test.Assertions

def assertElaboratesAndProducesDag (name : String) (code : String) (line col : Nat) : IO GenericDag := do
  IO.println s!"\n  [{name}]"
  match ← elaborateAndComputeDag code line col with
  | .error e =>
    IO.println s!"  ✗ No DAG produced at position ({line}, {col}): {e}"
    throw <| IO.userError s!"Test failed: {name} - {e}"
  | .ok dag =>
    IO.println s!"  ✓ DAG produced with {dag.nodes.size} nodes"
    return dag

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

def testMonadicDoBlock : IO Unit := do
  let code := "import Init
def computation (a : Nat) : Option Nat := do
  let x <- some a
  let y <- some (x + 1)
  pure (x + y)
"
  let dag ← assertElaboratesAndProducesDag "monadic do-block" code 3 5
  dag.assertNotEmpty "DAG not empty"
  dag.assertValidParentRefs "valid parent refs"
  dag.assertNoDebruijnIndices "no de Bruijn indices"
  dag.assertMinNodeCount "has monadic bind nodes" 2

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

def testPolymorphicExpectedType : IO Unit := do
  let code := "import Init
def merge [Ord α] (xs : List α) (ys : List α) : List α :=
  match xs, ys with
  | [], _ => ys
  | _, [] => xs
  | x'::xs', y'::ys' =>
    match Ord.compare x' y' with
    | .lt | .eq => x' :: merge xs' (y' :: ys')
    | .gt => y' :: merge (x'::xs') ys'
"
  let dag ← assertElaboratesAndProducesDag "polymorphic expected type" code 7 6
  dag.assertNotEmpty "DAG not empty"
  dag.assertJsonLacks "no raw free variables" "_fvar"

def testMatchOnTwoDiscriminants : IO Unit := do
  let code := "import Init
def pick (first second : Nat) : Nat :=
  match first, second with
  | 0, value => value
  | value, _ => value
"
  let dag ← assertElaboratesAndProducesDag "match on two discriminants" code 3 4
  dag.assertNodeKindCount "one branch per arm" "branch" 2

def runTests : IO Unit := do
  printSection "DataFlow Tests"

  testInsertFunction
  testSimpleLetBinding
  testLambdaWithLet
  testMonadicDoBlock
  testMatchExpression
  testPolymorphicExpectedType
  testMatchOnTwoDiscriminants

  IO.println "\n  All DataFlow tests passed"

end Test.DataFlow
