import Test.DataFlow
import Test.EffectFlow
import Test.Diagnostics
import Test.SemanticTableau
import Test.TreeFiltering
import Test.TacticTiming

def main : IO Unit := do
  IO.println "LeanPrism Unit Tests"
  IO.println "=================="

  Test.DataFlow.runTests
  Test.EffectFlow.runTests
  Test.Diagnostics.runTests
  Test.TreeFiltering.runTests
  Test.TacticTiming.runTests

  IO.println "\n══════════════════════════════════════════════════════════════"
  IO.println "  All unit tests passed"
  IO.println "══════════════════════════════════════════════════════════════"
