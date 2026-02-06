import Tests.Unit.DataFlow
import Tests.Unit.EffectFlow

def main : IO Unit := do
  IO.println "LeanPrism Unit Tests"
  IO.println "=================="

  Tests.Unit.DataFlow.runTests
  Tests.Unit.EffectFlow.runTests

  IO.println "\n══════════════════════════════════════════════════════════════"
  IO.println "  All unit tests passed"
  IO.println "══════════════════════════════════════════════════════════════"
