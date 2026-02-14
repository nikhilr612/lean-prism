import Lean
import Lean.Server.FileWorker
import Lean.Server.Watchdog
import Lean.Server.Requests
import Lean.Widget.InteractiveDiagnostic
import LeanPrism.Protocol
import LeanPrism.GraphError
import LeanPrism.TcpServer
import LeanPrism.Generator
import LeanPrism.SemanticTableau.Builder

open Lean Elab Server Lsp JsonRpc
open Lean.Server.FileWorker Lean.Server.Snapshots
open LeanPrism (ensureTuiServer GraphError)
open LeanPrism.Generator (DagContext)
open LeanPrism.SemanticTableau (DiagnosticsArray)

deriving instance FromJson for Lsp.DocumentHighlightKind
deriving instance FromJson for Lsp.DocumentHighlight

namespace LeanPrism

/-- Cached cursor position for rebroadcasting after edits. -/
initialize lastCursorRef : IO.Ref (Option (String × Lsp.Position)) ← IO.mkRef none

/--  Uses `toDiagnostic` to strip interactive elements from the message. -/
def convertDiagnostic (diag : Widget.InteractiveDiagnostic) : LeanPrism.DiagnosticInfo :=
  let plainDiag := diag.toDiagnostic
  let sev : LeanPrism.DiagnosticSeverity := match diag.severity? with
    | some .error => .error
    | some .warning => .warning
    | _ => .info
  { message := plainDiag.message, severity := sev }

/-- Get all diagnostics from the document's accumulated diagnostics. -/
def collectAllDiagnostics (doc : EditableDocument) : IO DiagnosticsArray := do
  let interactiveDiags ← doc.diagnosticsRef.get
  return interactiveDiags.map fun diag =>
    let info := convertDiagnostic diag
    (diag.range, info)

def computeGraph (snap : Snapshot) (position : Lsp.Position) : RequestM (Except GraphError GenericDag) := do
  let doc ← RequestM.readDoc
  let uri := doc.meta.uri
  let ctx : DagContext := { fileMap := doc.meta.text, fileUri := uri }
  let diagnostics ← collectAllDiagnostics doc
  -- Extract ContextInfo from the snapshot's InfoTree to run MetaM
  let ci? := snap.infoTree.foldInfo (init := none) fun ctx _ _ => some ctx
  match ci? with
  | some ci => ci.runMetaM {} (Generator.computeDag snap.infoTree position ctx diagnostics)
  | none => return .error .noTreesAvailable

@[server_rpc_method]
def getGraphHandler (params : Lsp.TextDocumentPositionParams) : RequestM (RequestTask GenericDag) := do
  RequestM.withWaitFindSnapAtPos params.position fun snap => do
    match ← computeGraph snap params.position with
    | .ok dag => return dag
    | .error e => throw (RequestError.internalError (toString e))

builtin_initialize
  Lean.Server.registerBuiltinRpcProcedure
    `LeanPrism.getCompleteProofDag Lsp.TextDocumentPositionParams GenericDag getGraphHandler

/-- Compute and broadcast proof DAG at the given cursor position. -/
def broadcastGraphAtPosition (position: Lsp.Position) : RequestM (RequestTask Unit) := do
  let doc ← RequestM.readDoc
  let uri := doc.meta.uri
  lastCursorRef.set (some (uri, position))
  let some srv ← ensureTuiServer (some (toString uri)) | return .pure ()

  -- Broadcast file focus notification (allows TUI to immediately switch files)
  srv.broadcast (.fileFocused (uri := uri) (focused := true))

  -- Broadcast cursor position immediately
  let cursorInfo : EditorCursorPosition := { uri, position, method := "hover" }
  srv.broadcast (.cursor (uri := cursorInfo.uri) (position := cursorInfo.position) (method := cursorInfo.method))

  let emitter := (← read).serverRequestEmitter
  setNavigateHandler fun navUri navPos => do
    let pos : Lsp.Position := { line := navPos.line, character := navPos.character }
    let range : Lsp.Range := { start := pos, «end» := pos }
    let params := Json.mkObj [
      ("uri", toJson navUri),
      ("takeFocus", toJson true),
      ("selection", toJson range)]
    let _ ← emitter "window/showDocument" params

  -- Compute and broadcast DAG using cached elaboration
  RequestM.withWaitFindSnapAtPos position fun snap => do
    match ← computeGraph snap position with
    | .ok dag => srv.broadcast (.dag (uri := uri) (position := position) (dag := some dag))
    | .error e => srv.broadcast (.error (error := toString e))

builtin_initialize
  Lean.Server.chainLspRequestHandler "textDocument/hover" Lsp.HoverParams (Option Lsp.Hover)
    fun params prevTask => do
      let _ ← broadcastGraphAtPosition params.position
      return prevTask

builtin_initialize
  Lean.Server.chainLspRequestHandler "textDocument/documentHighlight"
    Lsp.DocumentHighlightParams Lsp.DocumentHighlightResult
    fun params prevTask => do
      let _ ← broadcastGraphAtPosition params.position
      return prevTask

builtin_initialize
  Lean.Server.chainLspRequestHandler "$/lean/plainGoal"
    Lsp.PlainGoalParams (Option Lsp.PlainGoal)
    fun params prevTask => do
      let _ ← broadcastGraphAtPosition params.position
      return prevTask

builtin_initialize
  Lean.Server.chainLspRequestHandler "$/lean/plainTermGoal"
    Lsp.PlainTermGoalParams (Option Lsp.PlainTermGoal)
    fun params prevTask => do
      let _ ← broadcastGraphAtPosition params.position
      return prevTask

def rebroadcastAtLastPosition : RequestM (RequestTask Unit) := do
  let doc ← RequestM.readDoc
  let (uri, position) ← match ← lastCursorRef.get with
    | some (cachedUri, cachedPos) =>
        if doc.meta.uri != cachedUri then return .pure ()
        else pure (cachedUri, cachedPos)
    | none => pure (doc.meta.uri, ⟨0, 0⟩)
  let some srv ← ensureTuiServer (some (toString uri)) | return .pure ()
  RequestM.withWaitFindSnapAtPos position fun snap => do
    match ← computeGraph snap position with
    | .ok dag => srv.broadcast (.dag (uri := uri) (position := position) (dag := some dag))
    | .error e => srv.broadcast (.error (error := toString e))

builtin_initialize
  Lean.Server.chainLspRequestHandler "textDocument/documentColor"
    Lsp.DocumentColorParams (Array Lsp.ColorInformation)
    fun _ prevTask => do
      let _ ← rebroadcastAtLastPosition
      return prevTask

end LeanPrism
