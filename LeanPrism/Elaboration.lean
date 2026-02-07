import Lean.Elab.Frontend
import Lean.Elab.Import
import LeanPrism.Protocol

/-!
# Standalone Elaboration

Elaboration utilities for the `print-json` CLI and tests.
-/

open Lean Elab

namespace LeanPrism.Elaboration

/-- Result of elaborating source code. -/
structure ElaborationResult where
  env : Environment
  messages : MessageLog
  infoTrees : PersistentArray InfoTree
  fileMap : FileMap

/-- Check if elaboration succeeded (no errors). -/
def ElaborationResult.succeeded (result : ElaborationResult) : Bool :=
  !result.messages.hasErrors

/-- Convert MessageLog to DiagnosticsArray format for use with Builder.
    This is used by standalone elaboration (print-json) where we have direct
    access to the MessageLog rather than the LSP server's diagnosticsRef. -/
def messageLogToDiagnosticsArray (messages : MessageLog) : IO (Array (Lsp.Range × LeanPrism.DiagnosticInfo)) := do
  messages.toList.toArray.mapM fun msg => do
    -- Convert 1-indexed Lean positions to 0-indexed LSP positions
    let startPos : Lsp.Position := { line := msg.pos.line - 1, character := msg.pos.column - 1 }
    let endPos := match msg.endPos with
      | some ep => { line := ep.line - 1, character := ep.column - 1 : Lsp.Position }
      | none => startPos
    let range : Lsp.Range := { start := startPos, «end» := endPos }
    let text ← msg.data.toString
    let sev : LeanPrism.DiagnosticSeverity := match msg.severity with
      | .error => .error
      | .warning => .warning
      | _ => .info
    return (range, { message := text, severity := sev })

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

/-- Elaborate Lean source code from a string. -/
def elaborateCode (code : String) (fileName : String := "<input>") : IO ElaborationResult := do
  Lean.initSearchPath (← Lean.findSysroot)
  let inputCtx := Parser.mkInputContext code fileName
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let state ← Lean.Elab.IO.processCommands inputCtx parserState (Command.mkState env messages {})
  return {
    env := state.commandState.env
    messages := state.commandState.messages
    infoTrees := state.commandState.infoState.trees
    fileMap := inputCtx.fileMap
  }

end LeanPrism.Elaboration
