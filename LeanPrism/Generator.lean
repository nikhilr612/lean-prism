import Lean
import LeanPrism.Protocol
import LeanPrism.GraphError
import LeanPrism.Elaboration
import LeanPrism.DataFlow.Compute
import LeanPrism.DataFlow.Types
import LeanPrism.DataFlow.TermPatterns
import LeanPrism.EffectFlow.FlowDagBuilder
import LeanPrism.SemanticTableau.InfoTreeParser
import LeanPrism.SemanticTableau.Builder
import LeanPrism.NameUtils

/-!
# DAG Generator

Shared classification and dispatch for computing a `GenericDag` from an
`InfoTree`.  Used by both the LSP server and the `print-proof-graph-json` CLI.
-/

open Lean Elab Server
open LeanPrism (GraphError)
open LeanPrism.SemanticTableau.InfoTreeParser (parseInfoTree)
open LeanPrism.SemanticTableau (GenericDag.buildProof DiagnosticsArray hasTacticInfoAtPosition)
open LeanPrism.Elaboration (ElaborationResult elaborateCode messageLogToDiagnosticsArray)

namespace LeanPrism.Generator

abbrev DagContext := LeanPrism.SearchExpression.DagContext

/-! ## Classification -/

/-- The three kinds of DAG the generator can produce. -/
inductive DagKind
  | proof
  | effectFlow
  | dataFlow
  deriving Repr

instance : ToString DagKind where
  toString
    | .proof => "proof"
    | .effectFlow => "effectFlow"
    | .dataFlow => "dataFlow"

/-- Reason for how the classification was determined.
    Ordered from highest to lowest confidence. -/
inductive ClassificationReason
  | tacticInfoAtPosition   -- Highest: TacticInfo found at cursor
  | blockKindIsProof       -- High: Block declared as theorem/lemma/example
  | hasEffectfulTerms      -- Medium: Monadic expressions at position
  | treeModeHeuristic      -- Low: Fallback based on isTermModeTree
  deriving Repr

instance : ToString ClassificationReason where
  toString
    | .tacticInfoAtPosition => "tacticInfoAtPosition"
    | .blockKindIsProof => "blockKindIsProof"
    | .hasEffectfulTerms => "hasEffectfulTerms"
    | .treeModeHeuristic => "treeModeHeuristic"

/-- Result of tree classification with the reason for the decision. -/
structure ClassificationResult where
  kind : DagKind
  reason : ClassificationReason
  deriving Repr

instance : ToString ClassificationResult where
  toString r := s!"{r.kind} ({r.reason})"

/-- Position-aware classification of an InfoTree.
    Returns both the classification and the reason for diagnostics.
    Priority chain (highest to lowest confidence):
    1. TacticInfo at cursor position
    2. Block kind (theorem/lemma/example)
    3. Effectful terms at position
    4. Definition kind (def/abbrev default to dataFlow)
    5. Tree-wide term mode heuristic -/
def classifyTree (tree : InfoTree) (fileMap : FileMap) (position : Lsp.Position)
    : ClassificationResult := Id.run do
  -- Priority 1: Position-specific TacticInfo (most reliable)
  if hasTacticInfoAtPosition tree fileMap position then
    return { kind := .proof, reason := .tacticInfoAtPosition }

  -- Priority 2: Block kind (theorem/lemma/example are always proofs)
  let blockKind := LeanPrism.getBlockKind tree
  if blockKind.isSome && blockKind.any (fun k => k ∈ ["theorem", "lemma", "example"]) then
    return { kind := .proof, reason := .blockKindIsProof }

  -- Priority 3: Position-specific effectfulness
  if LeanPrism.EffectFlow.isEffectfulAtPosition tree fileMap position then
    return { kind := .effectFlow, reason := .hasEffectfulTerms }

  -- Priority 4: Definition kind (def/abbrev default to dataFlow even if they have termination proofs)
  if blockKind.isSome && blockKind.any (fun k => k ∈ ["definition", "abbreviation"]) then
    return { kind := .dataFlow, reason := .treeModeHeuristic }

  -- Priority 5: Tree-wide heuristic (fallback)
  if !LeanPrism.DataFlow.isTermModeTree tree then
    return { kind := .proof, reason := .treeModeHeuristic }

  return { kind := .dataFlow, reason := .treeModeHeuristic }

/-- Classify `tree` and run the matching builder.
    For proof trees, always returns a proof DAG (possibly empty) to prevent
    fallback to dataflow when parsing fails due to elaboration errors.
    If `diagnostics` is provided, they will be attached to nodes. -/
def computeDag (tree : InfoTree) (position : Lsp.Position)
    (ctx : DagContext) (diagnostics : SemanticTableau.DiagnosticsArray := #[]) : MetaM (Except GraphError GenericDag) := do
  let classification := classifyTree tree ctx.fileMap position
  match classification.kind with
  | .proof =>
    let name := LeanPrism.getBlockName tree
    let blockKind := LeanPrism.getBlockKind tree
    match ← parseInfoTree tree ctx.fileMap ctx.fileUri with
    | .error e => return .error e
    | .ok r =>
      if r.steps.isEmpty then
        return .ok { displayStyle := .proof, nodes := #[], metadata := Json.mkObj [],
                      blockName := name, blockKind := blockKind }
      return .ok (GenericDag.buildProof r.steps position ctx.fileMap name blockKind diagnostics)
  | .effectFlow =>
    LeanPrism.EffectFlow.computeEffectFlowDagPure tree position ctx.fileMap ctx.fileUri diagnostics
  | .dataFlow =>
    LeanPrism.DataFlow.computeFunctionalDagPure tree position ctx diagnostics

/-- Try each tree in order, returning the first successful DAG. -/
def computeDagFromTrees (trees : PersistentArray InfoTree)
    (position : Lsp.Position) (ctx : DagContext) (diagnostics : SemanticTableau.DiagnosticsArray := #[]) : MetaM (Except GraphError GenericDag) := do
  let mut lastError : Option GraphError := none
  for tree in trees.toList do
    match ← computeDag tree position ctx diagnostics with
    | .ok dag => return .ok dag
    | .error e => lastError := some e
  match lastError with
  | some e => return .error e
  | none => return .error .noTreesAvailable

/-- Elaborate code and compute DAG at a given position. -/
def elaborateAndComputeDag (code : String) (line col : Nat)
    (fileName : String := "<input>") : IO (Except GraphError GenericDag) := do
  let result ← elaborateCode code fileName
  if !result.succeeded then
    return .error .elaborationFailed
  let position : Lsp.Position := ⟨line, col⟩
  let ctx : DagContext := { fileMap := result.fileMap, fileUri := s!"file://{fileName}" }
  let diagnostics ← messageLogToDiagnosticsArray result.fileMap result.messages
  -- Extract first ContextInfo from trees
  let some firstTree := result.infoTrees[0]? | return .error .noTreesAvailable
  let ci? := firstTree.foldInfo (init := none) fun ctx _ _ => some ctx
  let some ci := ci? | return .error .noTreesAvailable
  { ci with env := result.env }.runMetaM {} (computeDagFromTrees result.infoTrees position ctx diagnostics)

end LeanPrism.Generator
