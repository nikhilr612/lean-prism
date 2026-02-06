import Lean
import LeanPrism.Protocol
import LeanPrism.Elaboration
import LeanPrism.DataFlow.Compute
import LeanPrism.DataFlow.Types
import LeanPrism.DataFlow.TermPatterns
import LeanPrism.EffectFlow.Compute
import LeanPrism.SemanticTableau.InfoTreeParser
import LeanPrism.SemanticTableau.Builder
import LeanPrism.NameUtils

/-!
# DAG Generator

Shared classification and dispatch for computing a `GenericDag` from an
`InfoTree`.  Used by both the LSP server and the `print-json` CLI.
-/

open Lean Elab Server
open LeanPrism.SemanticTableau.InfoTreeParser (parseInfoTree)
open LeanPrism.SemanticTableau (GenericDag.buildProof)
open LeanPrism.Elaboration (ElaborationResult elaborateCode)

namespace LeanPrism.Generator

abbrev DagContext := LeanPrism.SearchExpression.DagContext

/-! ## Classification -/

/-- The three kinds of DAG the generator can produce. -/
inductive DagKind
  | proof
  | effectFlow
  | dataFlow

/-- Pure, deterministic classification of an InfoTree. -/
def classifyTree (tree : InfoTree) : DagKind :=
  if !LeanPrism.DataFlow.isTermModeTree tree then .proof
  else if LeanPrism.EffectFlow.isEffectfulTree tree then .effectFlow
  else .dataFlow

/-- Classify `tree` and run the matching builder. -/
def computeDag (tree : InfoTree) (position : Lsp.Position)
    (ctx : DagContext) : IO (Option GenericDag) :=
  match classifyTree tree with
  | .proof => do
    let some r ← parseInfoTree tree ctx.fileMap ctx.fileUri
      | return none
    if r.steps.isEmpty then return none
    let name := LeanPrism.getBlockName tree
    let kind := LeanPrism.getBlockKind tree
    return some (GenericDag.buildProof r.steps position name kind)
  | .effectFlow =>
    LeanPrism.EffectFlow.computeEffectFlowDagPure tree position ctx.fileMap
  | .dataFlow =>
    LeanPrism.DataFlow.computeFunctionalDagPure tree position ctx

/-- Try each tree in order, returning the first successful DAG. -/
def computeDagFromTrees (trees : PersistentArray InfoTree)
    (position : Lsp.Position) (ctx : DagContext) : IO (Option GenericDag) := do
  for tree in trees.toList do
    let dag ← computeDag tree position ctx
    if dag.isSome then return dag
  return none

/-- Elaborate code and compute DAG at a given position. -/
def elaborateAndComputeDag (code : String) (line col : Nat)
    (fileName : String := "<input>") : IO (Option GenericDag) := do
  let result ← elaborateCode code fileName
  if !result.succeeded then return none
  let position : Lsp.Position := ⟨line, col⟩
  let ctx : DagContext := { fileMap := result.fileMap, fileUri := s!"file://{fileName}" }
  computeDagFromTrees result.infoTrees position ctx

end LeanPrism.Generator
