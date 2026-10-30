import Lean
import LeanPrism
import LeanPrism.Generator
import Test.Assertions

namespace Test.Diagnostics

open Lean
open LeanPrism LeanPrism.Generator
open Test.Assertions

private def elaborateDag (name : String) (code : String) (line col : Nat) : IO GenericDag := do
  IO.println s!"\n  [{name}]"
  match ← elaborateAndComputeDag code line col with
  | .error e =>
    IO.println s!"  ✗ No DAG produced at position ({line}, {col}): {e}"
    throw <| IO.userError s!"Test failed: {name} - {e}"
  | .ok dag =>
    IO.println s!"  ✓ DAG produced with {dag.nodes.size} nodes"
    return dag

private def nodesWithDiagnostics (dag : GenericDag) : Array GraphNode :=
  dag.nodes.filter (!·.diagnostics.isEmpty)

private def totalDiagnosticCount (dag : GenericDag) : Nat :=
  dag.nodes.foldl (init := 0) fun acc n => acc + n.diagnostics.size

private def nodeContent (node : GraphNode) : String := node.content.toPlainText

def testProofSorryAssignment : IO Unit := do
  let code := "import Init
theorem foo : True ∧ True := by
  constructor
  · trivial
  · sorry
"
  let dag ← elaborateDag "proof: sorry warning assigned to nearest node" code 2 3
  let withDiag := nodesWithDiagnostics dag
  assertTrue s!"exactly one node has diagnostics (got {withDiag.size})" (withDiag.size == 1)
  assertTrue s!"total diagnostic count is 1" (totalDiagnosticCount dag == 1)

def testProofTwoSorryNodes : IO Unit := do
  let code := "import Init
theorem bar : 1 + 1 = 2 ∧ 2 + 2 = 4 := by
  constructor
  · sorry
  · sorry
"
  let dag ← elaborateDag "proof: two sorry branches" code 2 3
  let withDiag := nodesWithDiagnostics dag
  assertTrue s!"at least one node has diagnostics (got {withDiag.size})" (withDiag.size >= 1)
  let total := totalDiagnosticCount dag
  for node in withDiag do
    assertTrue s!"node {node.id} has exactly 1 diagnostic" (node.diagnostics.size == 1)
  assertTrue s!"no duplicate diagnostics (total {total} == nodes {withDiag.size})" (total == withDiag.size)

def testProofNoDuplicateOnParent : IO Unit := do
  let code := "import Init
theorem baz : True ∧ True := by
  constructor
  · trivial
  · sorry
"
  let dag ← elaborateDag "proof: no diagnostic duplication on parent" code 2 3
  let withDiag := nodesWithDiagnostics dag
  let diagNodeIds := withDiag.map (·.id)
  for node in withDiag do
    if let some parentId := node.parent then
      assertTrue s!"parent {parentId} of diagnostic node {node.id} has no diagnostic"
        (!diagNodeIds.contains parentId)

def testProofDiagnosticMarksIncomplete : IO Unit := do
  let code := "import Init
theorem qux : True ∧ True := by
  constructor
  · trivial
  · sorry
"
  let dag ← elaborateDag "proof: diagnostic node not marked complete" code 2 3
  let withDiag := nodesWithDiagnostics dag
  assertTrue s!"has diagnostic node(s)" (withDiag.size >= 1)
  for node in withDiag do
    let isComplete := match node.metadata.getObjValAs? Bool "is_complete" with
      | .ok b => b
      | _ => true
    assertTrue s!"node {node.id} with diagnostic is not marked complete" (!isComplete)

def testDataFlowSorry : IO Unit := do
  let code := "import Init
def myFun (n : Nat) : Nat :=
  let x := sorry
  x + 1
"
  let dag ← elaborateDag "dataflow: sorry produces diagnostic" code 3 5
  let withDiag := nodesWithDiagnostics dag
  assertTrue s!"at least one node has diagnostics (got {withDiag.size})" (withDiag.size >= 1)
  let total := totalDiagnosticCount dag
  assertTrue s!"no duplicate diagnostics (total {total} <= nodes {withDiag.size})"
    (total <= withDiag.size)

def testEffectFlowSorry : IO Unit := do
  let code := "import Init
def myComputation : Option Nat := do
  let x ← some 1
  let _ ← (sorry : Option Nat)
  pure x
"
  let dag ← elaborateDag "effectflow: sorry produces diagnostic" code 3 5
  let withDiag := nodesWithDiagnostics dag
  assertTrue s!"at least one node has diagnostics (got {withDiag.size})" (withDiag.size >= 1)
  let total := totalDiagnosticCount dag
  assertTrue s!"no duplicate diagnostics (total {total} <= nodes {withDiag.size})"
    (total <= withDiag.size)

def testDiagnosticRangeStartsAtError : IO Unit := do
  IO.println "\n  [diagnostic range starts at the error]"
  let code := "import Init
def mismatch : Nat := \"text\"
"
  let result ← LeanPrism.Elaboration.elaborateCode code
  let diagnostics ← LeanPrism.Elaboration.messageLogToDiagnosticsArray result.fileMap result.messages
  let errorStarts := diagnostics.toList.map fun (range, _) => range.start
  assertTrue s!"error starts at line 1, character 22 (got {errorStarts.map fun pos => (pos.line, pos.character)})"
    (errorStarts.contains ⟨1, 22⟩)

def runTests : IO Unit := do
  printSection "Diagnostic Assignment Tests"

  testProofSorryAssignment
  testProofTwoSorryNodes
  testProofNoDuplicateOnParent
  testProofDiagnosticMarksIncomplete
  testDataFlowSorry
  testEffectFlowSorry
  testDiagnosticRangeStartsAtError

  IO.println "\n  All Diagnostic tests passed"

end Test.Diagnostics
