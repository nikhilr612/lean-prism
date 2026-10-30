import Lean
import LeanPrism
import LeanPrism.Generator
import Test.Assertions

namespace Test.EffectFlow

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

def testLibraryDefinitionsStayFolded : IO Unit := do
  let code := "import Init
def bufsize : USize := 20 * 1024

partial def dump (stream : IO.FS.Stream) : IO Unit := do
  let buf ← stream.read bufsize
  if buf.isEmpty then
    pure ()
  else
    let stdout ← IO.getStdout
    stdout.write buf
    dump stream
"
  let dag ← assertElaboratesAndProducesDag "library definitions stay folded" code 8 4
  dag.assertNotEmpty "DAG not empty"
  dag.assertBindingNamesWithin "only user bindings are shown" ["stream", "buf", "stdout"]

def testStringInterpolationStaysFolded : IO Unit := do
  let code := "import Init
def fileStream (filename : System.FilePath) : IO (Option IO.FS.Stream) := do
  let fileExists ← filename.pathExists
  if not fileExists then
    let stderr ← IO.getStderr
    stderr.putStrLn s!\"File not found: {filename}\"
    pure none
  else
    let handle ← IO.FS.Handle.mk filename IO.FS.Mode.read
    pure (some (IO.FS.Stream.ofHandle handle))
"
  let dag ← assertElaboratesAndProducesDag "string interpolation stays folded" code 4 4
  dag.assertNotEmpty "DAG not empty"
  dag.assertBindingNamesWithin "only user bindings are shown" ["filename", "fileExists", "stderr", "handle"]

def testMatchArmsBecomeBranches : IO Unit := do
  let code := "import Init
structure LetterCounts where
  vowels : Nat
  consonants : Nat

def countLetters (str : String) : StateT LetterCounts (Except String) Unit :=
  let rec loop (chars : List Char) := do
    match chars with
    | [] => pure ()
    | c :: cs =>
      let st ← get
      let st' ←
        if c.isAlpha then
          pure {st with vowels := st.vowels + 1}
        else throw \"not a letter\"
      set st'
      loop cs
  loop str.toList
"
  let dag ← assertElaboratesAndProducesDag "match arms become branches" code 10 6
  dag.assertBranchWithArms "both match arms are shown" 2
  dag.assertHasNodeKind "second arm reads the state" "stateRead"
  dag.assertHasNodeKind "second arm writes the state" "stateWrite"
  dag.assertEdgeLabel "empty list arm is labelled by its pattern" "[]"
  dag.assertEdgeLabel "cons arm is labelled by its pattern" "c :: cs"
  dag.assertBindingNamesWithin "no artificial unit binder" ["str", "chars", "c", "cs", "st", "st'"]
  dag.assertNodeKindSpansLine "bind in a match arm covers only its statement" "effectBind" 10

def testDoIfBranchesPointAtTheirStatements : IO Unit := do
  let code := "import Init
def choose (flag : Bool) : StateM Nat Unit := do
  if flag then
    set 1
  else
    set 2
"
  let dag ← assertElaboratesAndProducesDag "do-if branches point at their statements" code 3 4
  dag.assertNodeKindOnLine "then branch is on its own line" "stateWrite" 3
  dag.assertNodeKindOnLine "else branch is on its own line" "stateWrite" 5

def testPureHelpersAreNotEffects : IO Unit := do
  let code := "import Init
def pickState (values : List Nat) : StateM Nat Nat := do
  let current ← get
  let updated := values.set 0 current
  let found := updated.head?.bind fun value => some (value + 1)
  pure (found.getD 0)
"
  let dag ← assertElaboratesAndProducesDag "pure helpers are not effects" code 2 4
  dag.assertNodeKindCount "List.set is not a state write" "stateWrite" 0
  dag.assertNodeKindCount "Option.bind is not a monadic bind" "effectBind" 1

def runTests : IO Unit := do
  printSection "EffectFlow Tests"

  testOptionMonad
  testStateMonad
  testIOMonad
  testSequentialBinds
  testNestedDoBlocks
  testLibraryDefinitionsStayFolded
  testStringInterpolationStaysFolded
  testMatchArmsBecomeBranches
  testDoIfBranchesPointAtTheirStatements
  testPureHelpersAreNotEffects

  IO.println "\n  All EffectFlow tests passed"

end Test.EffectFlow
