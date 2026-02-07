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
import LeanPrism.Logging

/-!
# DAG Generator

Shared classification and dispatch for computing a `GenericDag` from an
`InfoTree`.  Used by both the LSP server and the `print-json` CLI.
-/

open Lean Elab Server
open LeanPrism.SemanticTableau.InfoTreeParser (parseInfoTree goalsAt?)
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

/-- Check if there are TacticInfo nodes at the cursor position.
    This is the most reliable way to detect if we're in a tactic proof,
    even when there are elaboration errors. -/
def hasTacticInfoAtPosition (tree : InfoTree) (fileMap : FileMap) (position : Lsp.Position) : Bool :=
  let hoverPos := fileMap.lspPosToUtf8Pos position
  !(goalsAt? tree fileMap hoverPos).isEmpty

/-- Position-aware classification of an InfoTree.
    First checks for TacticInfo at the cursor position (most reliable),
    then falls back to tree-wide heuristics. -/
def classifyTree (tree : InfoTree) (fileMap : FileMap) (position : Lsp.Position) : IO DagKind := do
  -- First: check if there are any TacticInfo nodes at the cursor position
  -- This is the most reliable indicator that we're in a tactic proof
  if hasTacticInfoAtPosition tree fileMap position then
    return .proof
  -- Second: check block kind (theorem/lemma/example are always proofs)
  let blockKind := LeanPrism.getBlockKind tree
  if blockKind.isSome && blockKind.any (fun k => k ∈ ["theorem", "lemma", "example"]) then
    return .proof
  -- Third: fall back to tree-wide heuristics
  let isTermMode := LeanPrism.DataFlow.isTermModeTree tree
  let isEffectful := LeanPrism.EffectFlow.isEffectfulTree tree
  if !isTermMode then return .proof
  else if isEffectful then return .effectFlow
  else return .dataFlow

/-- Classify `tree` and run the matching builder.
    For proof trees, always returns a proof DAG (possibly empty) to prevent
    fallback to dataflow when parsing fails due to elaboration errors. -/
def computeDag (tree : InfoTree) (position : Lsp.Position)
    (ctx : DagContext) : IO (Option GenericDag) := do
  match ← classifyTree tree ctx.fileMap position with
  | .proof => do
    let name := LeanPrism.getBlockName tree
    let blockKind := LeanPrism.getBlockKind tree
    let some r ← parseInfoTree tree ctx.fileMap ctx.fileUri
      | return some { displayStyle := .proof, nodes := #[], metadata := Json.mkObj [],
                      blockName := name, blockKind := blockKind }
    if r.steps.isEmpty then
      return some { displayStyle := .proof, nodes := #[], metadata := Json.mkObj [],
                    blockName := name, blockKind := blockKind }
    return some (GenericDag.buildProof r.steps position name blockKind)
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
