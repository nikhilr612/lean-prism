import Lean
import Lean.Elab.Frontend
import LeanDag.Protocol
import LeanDag.DataFlow.Compute
import LeanDag.DataFlow.Types
import LeanDag.DataFlow.TermPatterns  -- Registers dataflow rules via initialize
import LeanDag.EffectFlow.Compute
import LeanDag.SemanticTableau.InfoTreeParser
import LeanDag.SemanticTableau.Builder
import LeanDag.NameUtils

/-!
# Standalone Elaboration and DAG Computation

This module provides standalone file elaboration and DAG computation
without requiring the LSP server infrastructure. Useful for debugging
and command-line tools.
-/

open Lean Elab Server
open LeanDag.SemanticTableau.InfoTreeParser (parseInfoTreePure)
open LeanDag.SemanticTableau (GenericDag.buildProof)

namespace LeanDag.Standalone

/-- Result of elaborating a file. -/
structure ElaborationResult where
  env : Environment
  messages : MessageLog
  infoTrees : PersistentArray InfoTree
  fileMap : FileMap

/-- Configuration for standalone DAG computation. -/
structure StandaloneConfig where
  filePath : System.FilePath
  position : Lsp.Position

open Lean.Elab in
/-- Process commands one at a time, stopping once the parser position passes `target`. -/
partial def processCommandsUntil (target : String.Pos.Raw) : Frontend.FrontendM Unit := do
  let ps ← Frontend.getParserState
  if ps.pos > target then return
  let done ← Frontend.processCommand
  if done then return
  processCommandsUntil target

/-- Elaborate a Lean file up to `position` and return the result with InfoTrees. -/
def elaborateFile (filePath : System.FilePath) (position : Lsp.Position) : IO ElaborationResult := do
  let code ← IO.FS.readFile filePath
  Lean.initSearchPath (← Lean.findSysroot)
  let inputCtx := Parser.mkInputContext code filePath.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx

  let targetPos := inputCtx.fileMap.lspPosToUtf8Pos position
  let ctx : Frontend.Context := { inputCtx }
  let initState : Frontend.State := {
    commandState := Command.mkState env messages {}
    parserState
    cmdPos := parserState.pos
  }
  let (_, finalState) ←
    (processCommandsUntil targetPos |>.run ctx).run initState

  return {
    env := finalState.commandState.env
    messages := finalState.commandState.messages
    infoTrees := finalState.commandState.infoState.trees
    fileMap := inputCtx.fileMap
  }

/-- Check if elaboration succeeded (no errors). -/
def elaborationSucceeded (result : ElaborationResult) : Bool :=
  !result.messages.hasErrors

/-- Get error messages from elaboration. -/
def getErrors (result : ElaborationResult) : IO (List String) := do
  let errMsgs := result.messages.toList.filter (·.severity == .error)
  errMsgs.mapM fun msg => do
    let text ← msg.data.toString
    pure s!"[line {msg.pos.line}, col {msg.pos.column}] {text}"

/-- Find the InfoTree that contains the given position.
    Returns the first tree where the position falls within the tree's range. -/
def findInfoTreeAtPosition (result : ElaborationResult) (position : Lsp.Position)
    : Option InfoTree := do
  -- Convert position to byte position
  let bytePos := result.fileMap.lspPosToUtf8Pos position
  -- Find tree that contains this position
  result.infoTrees.toList.find? fun tree =>
    tree.foldInfo (init := false) fun _ctx info acc =>
      acc || match info.pos?, info.tailPos? with
        | some start, some stop => start <= bytePos && bytePos <= stop
        | _, _ => false

/-- Check if an InfoTree contains tactic info (proof mode). -/
def hasTacticInfo (tree : InfoTree) : Bool :=
  tree.foldInfo (init := false) fun _ info acc =>
    acc || info matches .ofTacticInfo _

/-- Compute proof DAG from an InfoTree. Pure version. -/
def computeProofDagPure (infoTree : InfoTree) (position : Lsp.Position)
    (text : FileMap) (fileUri : String) : IO (Option GenericDag) := do
  let some parseResult ← parseInfoTreePure infoTree text fileUri
    | return none
  if parseResult.steps.isEmpty then return none
  let definitionName := LeanDag.getDefinitionName infoTree
  return some (GenericDag.buildProof parseResult.steps position definitionName)

/-- Try to compute a DAG from a single InfoTree. -/
def tryComputeDag (tree : InfoTree) (position : Lsp.Position)
    (fileMap : FileMap) (fileUri : String) : IO (Option GenericDag) := do
  -- First check if effectful (monadic) code
  let isEffectful ← LeanDag.EffectFlow.isEffectfulTree tree
  if isEffectful then
    let dag ← LeanDag.EffectFlow.computeEffectFlowDagPure tree position fileMap
    if dag.isSome then return dag

  -- Then check for term-mode code (dataflow)
  let isTermMode := LeanDag.DataFlow.isTermModeTree tree
  if isTermMode then
    let dag ← LeanDag.DataFlow.computeFunctionalDagPure tree position fileMap fileUri
    if dag.isSome then return dag

  -- Finally try tactic mode (proof)
  let hasTactics := hasTacticInfo tree
  if hasTactics then
    let dag ← computeProofDagPure tree position fileMap fileUri
    if dag.isSome then return dag

  return none

/-- Compute DAG from elaboration result at a given position.
    Dispatches to appropriate DAG builder based on code type. -/
def computeDagStandalone (result : ElaborationResult) (position : Lsp.Position)
    (fileUri : String) : IO (Option GenericDag) := do
  -- Find the InfoTree containing the position
  let some infoTree := findInfoTreeAtPosition result position
    | do
      IO.eprintln s!"No InfoTree found at position {position.line + 1}:{position.character + 1}"
      -- Fall back to trying all trees
      for tree in result.infoTrees.toList do
        let dag ← tryComputeDag tree position result.fileMap fileUri
        if dag.isSome then return dag
      return none

  -- Try to compute DAG from the found tree
  let dag ← tryComputeDag infoTree position result.fileMap fileUri
  if dag.isSome then return dag

  -- If the specific tree didn't work, try all trees as fallback
  for tree in result.infoTrees.toList do
    let dag ← tryComputeDag tree position result.fileMap fileUri
    if dag.isSome then return dag

  return none

end LeanDag.Standalone
