import Lean
import LeanPrism
import LeanPrism.LspServer
import LeanPrism.Generator
import LeanPrism.Elaboration
import Test.Assertions

namespace Test.TreeFiltering

open Lean Elab Server
open LeanPrism LeanPrism.Elaboration LeanPrism.Generator
open Test.Assertions

private def multiTheoremCode :=
  "import Init
theorem thm_a : True := trivial

theorem thm_b : True ∧ True := by
  constructor
  · sorry
  · trivial
"

private def multiTheoremCodeWithError :=
  "import Init
theorem thm_a : True := trivial

theorem thm_b : True ∧ True := by
  constructor
  · sorry_bad
  · trivial
"

def testCorrectTreeSelectedAmongMultiple : IO Unit := do
  printSubsection "multi-theorem: correct tree selected at position"
  let result ← elaborateCode multiTheoremCode
  let trees := result.infoTrees.toArray
  let fileMap := result.fileMap
  let docMeta : DocumentMeta := {
    uri := "file://<test>"
    mod := .anonymous
    version := 0
    text := fileMap
    dependencyBuildMode := .never
  }
  let position : Lsp.Position := ⟨4, 4⟩
  match ← computeGraphFromTrees trees position docMeta #[] with
  | .ok dag =>
    IO.println s!"  ✓ DAG produced with {dag.nodes.size} nodes"
    match dag.blockName with
    | some name =>
      assertTrue s!"blockName is thm_b (got {name})" (name == "thm_b")
    | none =>
      throw <| IO.userError "blockName is none, expected thm_b"
  | .error e =>
    throw <| IO.userError s!"expected DAG for thm_b, got error: {e}"

def testErrorDoesNotLeakToOtherTheorem : IO Unit := do
  printSubsection "multi-theorem: error in thm_b does not produce thm_a graph"
  let result ← elaborateCode multiTheoremCodeWithError
  let trees := result.infoTrees.toArray
  let fileMap := result.fileMap
  let docMeta : DocumentMeta := {
    uri := "file://<test>"
    mod := .anonymous
    version := 0
    text := fileMap
    dependencyBuildMode := .never
  }
  let position : Lsp.Position := ⟨4, 4⟩
  match ← computeGraphFromTrees trees position docMeta #[] with
  | .ok dag =>
    match dag.blockName with
    | some name =>
      assertTrue s!"blockName is NOT thm_a (got {name})" (name != "thm_a")
    | none => IO.println "  ✓ no blockName (acceptable for error case)"
    IO.println s!"  ✓ DAG produced with {dag.nodes.size} nodes, not from wrong theorem"
  | .error _ =>
    IO.println "  ✓ error returned (correct: broken theorem should not produce another theorem's graph)"

def runTests : IO Unit := do
  printSection "Tree Filtering Tests"
  testCorrectTreeSelectedAmongMultiple
  testErrorDoesNotLeakToOtherTheorem
  IO.println "\n  All Tree Filtering tests passed"

end Test.TreeFiltering
