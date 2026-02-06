import Lean
import LeanDag.Protocol
import LeanDag.Elaboration
import LeanDag.DataFlow.Compute
import LeanDag.DataFlow.Types
import LeanDag.DataFlow.TermPatterns
import LeanDag.EffectFlow.Compute
import LeanDag.SemanticTableau.InfoTreeParser
import LeanDag.SemanticTableau.Builder
import LeanDag.NameUtils

/-!
# DAG Generator

Shared classification and dispatch for computing a `GenericDag` from an
`InfoTree`.  Used by both the LSP server and the `print-json` CLI.
-/

open Lean Elab Server
open LeanDag.SemanticTableau.InfoTreeParser (parseInfoTree)
open LeanDag.SemanticTableau (GenericDag.buildProof)
open LeanDag.Elaboration (ElaborationResult elaborateCode)

namespace LeanDag.Generator

abbrev DagContext := LeanDag.SearchExpression.DagContext

/-! ## Classification -/

/-- The three kinds of DAG the generator can produce. -/
inductive DagKind
  | proof
  | effectFlow
  | dataFlow

/-- Pure, deterministic classification of an InfoTree. -/
def classifyTree (tree : InfoTree) : DagKind :=
  if !LeanDag.DataFlow.isTermModeTree tree then .proof
  else if LeanDag.EffectFlow.isEffectfulTree tree then .effectFlow
  else .dataFlow

/-- Classify `tree` and run the matching builder. -/
def computeDag (tree : InfoTree) (position : Lsp.Position)
    (ctx : DagContext) : IO (Option GenericDag) :=
  match classifyTree tree with
  | .proof => do
    let some r ← parseInfoTree tree ctx.fileMap ctx.fileUri
      | return none
    if r.steps.isEmpty then return none
    let name := LeanDag.getBlockName tree
    let kind := LeanDag.getBlockKind tree
    return some (GenericDag.buildProof r.steps position name kind)
  | .effectFlow =>
    LeanDag.EffectFlow.computeEffectFlowDagPure tree position ctx.fileMap
  | .dataFlow =>
    LeanDag.DataFlow.computeFunctionalDagPure tree position ctx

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

end LeanDag.Generator
