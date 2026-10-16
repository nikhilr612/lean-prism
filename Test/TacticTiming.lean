import Lean
import LeanPrism
import LeanPrism.Generator
import Test.Assertions

namespace Test.TacticTiming

open Lean
open LeanPrism LeanPrism.Generator
open Test.Assertions

private def selfElaborationNs? (node : GraphNode) : Option Nat :=
  (node.metadata.getObjValD "metrics" |>.getObjValAs? Nat "tactic_self_elaboration_ns").toOption

def testTacticNodesShowElaborationTime : IO Unit := do
  printSubsection "proof: tactic nodes carry their own elaboration time"
  let code := "import Init
theorem commute : ∀ a b c : Nat, a + b + c = c + b + a := by
  intro a b c
  omega
"
  let dag ← match ← elaborateAndComputeDag code 3 2 with
    | .ok dag => pure dag
    | .error e => throw <| IO.userError s!"Test failed: no DAG produced: {e}"
  let selfTimes := dag.nodes.map selfElaborationNs?
  assertTrue s!"every tactic node has tactic_self_elaboration_ns ({dag.nodes.size} nodes)"
    (!dag.nodes.isEmpty && selfTimes.all Option.isSome)
  assertTrue "some tactic node has tactic_self_elaboration_ns > 0"
    (selfTimes.any (·.getD 0 > 0))

def runTests : IO Unit := do
  printSection "Tactic Timing Tests"
  testTacticNodesShowElaborationTime
  IO.println "\n  All Tactic Timing tests passed"

end Test.TacticTiming
