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
open LeanPrism (ensureTuiServer tuiServerRef GraphError)
open LeanPrism.Generator (DagContext)
open LeanPrism.SemanticTableau (DiagnosticsArray)

deriving instance FromJson for Lsp.DocumentHighlightKind
deriving instance FromJson for Lsp.DocumentHighlight

namespace LeanPrism

initialize lastCursorPositionRef : IO.Ref (Std.HashMap String Lsp.Position) ← IO.mkRef {}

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
  let interactiveDiags ← doc.collectCurrentDiagnostics
  return interactiveDiags.toArray.map fun diag =>
    let info := convertDiagnostic diag
    (diag.range, info)

def computeGraph (snap : Snapshot) (position : Lsp.Position) : ExceptT GraphError RequestM GenericDag := do
  let doc ← RequestM.readDoc
  let uri := doc.meta.uri
  let ctx : DagContext := { fileMap := doc.meta.text, fileUri := uri }
  let diagnostics ← collectAllDiagnostics doc
  -- Extract ContextInfo from the snapshot's InfoTree to run MetaM
  let ci? := snap.infoTree.foldInfo (init := none) fun ctx _ _ => some ctx
  match ci? with
  | some ci => <- ci.runMetaM {} (Generator.computeDag snap.infoTree position ctx diagnostics)
  | none => throw .noTreesAvailable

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
  lastCursorPositionRef.modify (·.insert (toString uri) position)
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

builtin_initialize
  Lean.Server.chainLspRequestHandler "textDocument/completion"
    Lsp.CompletionParams Lsp.CompletionList
    fun params prevTask => do
      let _ ← broadcastGraphAtPosition params.position
      return prevTask

private def treeRootRange? : Elab.InfoTree → Option Lean.Syntax.Range
  | .context _ inner => treeRootRange? inner
  | .node info _ => info.stx.getRangeWithTrailing? (canonicalOnly := true)
  | _ => none

def computeGraphFromTrees
    (trees : Array Elab.InfoTree) (position : Lsp.Position)
    (docMeta : DocumentMeta)
    (interactiveDiags : Array Widget.InteractiveDiagnostic)
    : IO (Except GraphError GenericDag) := do
  let ctx : DagContext := { fileMap := docMeta.text, fileUri := docMeta.uri }
  let diagnostics : DiagnosticsArray := interactiveDiags.map fun diag =>
    (diag.range, convertDiagnostic diag)
  let hoverPos := docMeta.text.lspPosToUtf8Pos position
  let mut lastError : Option GraphError := none
  for tree in trees do
    match treeRootRange? tree with
    | some range =>
      if !docMeta.text.rangeContainsHoverPos range hoverPos then continue
    | none => continue
    let some ci := tree.foldInfo (init := none) fun ctx _ _ => some ctx
      | continue
    match ← ci.runMetaM {} (Generator.computeDag tree position ctx diagnostics) with
    | .ok dag => return .ok dag
    | .error e => lastError := some e
  match lastError with
  | some e => return .error e
  | none => return .error .noTreesAvailable

builtin_initialize
  Lean.Server.FileWorker.registerOnDocumentReported fun docMeta diags trees => do
    let positions ← lastCursorPositionRef.get
    let some position := positions.get? (toString docMeta.uri)
      | return
    let some srv ← tuiServerRef.get
      | return
    let _ ← ServerTask.IO.asTask do
      match ← computeGraphFromTrees trees position docMeta diags with
      | .ok dag =>
        srv.broadcast (.dag (uri := docMeta.uri) (position := position) (dag := some dag))
      | .error e =>
        srv.broadcast (.error (error := toString e))

end LeanPrism
