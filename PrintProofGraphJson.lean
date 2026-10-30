import LeanPrism.Elaboration
import LeanPrism.Generator
import LeanPrism.Logging

set_option trace.LeanPrism true
set_option trace.LeanPrism.server true
set_option trace.LeanPrism.dag true



open Lean LeanPrism
open LeanPrism.Elaboration (ElaborationResult elaborateFile messageLogToDiagnosticsArray)
open LeanPrism.Generator (DagContext computeDagFromTrees)

def parsePosition (s : String) : Option Lsp.Position := do
  let parts := s.splitOn ":"
  guard (parts.length == 2)
  let line ← parts[0]?.bind String.toNat?
  let col ← parts[1]?.bind String.toNat?
  guard (line > 0 && col > 0)
  return ⟨line - 1, col - 1⟩

structure Config where
  filePath : System.FilePath
  position : Lsp.Position

def parseArgs (args : List String) : Option Config := do
  guard (args.length == 2)
  let position ← parsePosition args[1]!
  return { filePath := args[0]!, position }

def filePathToUri (path : System.FilePath) : IO String := do
  let absPath ← IO.FS.realPath path
  return s!"file://{absPath}"

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | none =>
    IO.eprintln "Usage: print-proof-graph-json <filename> <line>:<column>"
    IO.eprintln ""
    IO.eprintln "Position format: 1-indexed (editor style)"
    IO.eprintln "  Line 1 is the first line"
    IO.eprintln "  Column 1 is the first character"
    IO.eprintln ""
    IO.eprintln "Example:"
    IO.eprintln "  lake exe print-proof-graph-json Demo/Basic.lean 10:5"
    return 1
  | some config =>
    unless (← config.filePath.pathExists) do
      IO.eprintln s!"Error: File not found: {config.filePath}"
      return 1

    let result ← elaborateFile config.filePath config.position

    if result.messages.hasErrors then
      IO.eprintln "Elaboration had errors (continuing anyway):"
      for msg in result.messages.toList.filter (·.severity == .error) do
        let text ← msg.data.toString
        IO.eprintln s!"  [line {msg.pos.line}, col {msg.pos.column}] {text}"

    let fileUri ← filePathToUri config.filePath
    let ctx : DagContext := { fileMap := result.fileMap, fileUri }
    let diagnostics ← messageLogToDiagnosticsArray result.fileMap result.messages
    let coreCtx : Core.Context := { fileName := config.filePath.toString, fileMap := result.fileMap }
    let coreState : Core.State := { env := result.env }
    let (dagResult, _) ← (Meta.MetaM.run' (computeDagFromTrees result.infoTrees config.position ctx diagnostics)).toIO coreCtx coreState
    match dagResult with
    | Except.ok dag =>
      IO.println (toJson dag).pretty
      return 0
    | Except.error e =>
      IO.eprintln s!"Error generating DAG: {e}"
      return 1
