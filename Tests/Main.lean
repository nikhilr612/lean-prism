import Tests.Unit.ProofDag
import Tests.Unit.ProofState
import Tests.Unit.FunctionalDag
import Tests.Integration.Basic
import Tests.Integration.ProofDag
import Tests.Integration.Boundary
import Tests.Integration.Tactics
import Tests.Integration.Unicode

unsafe def main : IO Unit := do
  IO.println "LeanDag Tests"
  IO.println "============="

  -- Unit tests (no external dependencies)
  Tests.Unit.ProofDag.runTests
  Tests.Unit.ProofState.runTests
  Tests.Unit.FunctionalDag.runTests

  -- RPC integration tests (require lean-dag binary)
  Tests.Integration.Basic.runTests
  Tests.Integration.ProofDag.runTests
  Tests.Integration.Boundary.runTests
  Tests.Integration.Tactics.runTests
  Tests.Integration.Unicode.runTests

  IO.println "\n══════════════════════════════════════════════════════════════"
  IO.println "  All tests passed"
  IO.println "══════════════════════════════════════════════════════════════"
