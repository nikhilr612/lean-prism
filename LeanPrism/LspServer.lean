import Lean
import Lean.Server.FileWorker
import Lean.Server.Watchdog
import Lean.Server.Requests
import Lean.Widget.InteractiveDiagnostic
import LeanPrism.Protocol
import LeanPrism.TcpServer
import LeanPrism.Generator
import LeanPrism.SemanticTableau.Builder

open Lean Elab Server Lsp JsonRpc
open Lean.Server.FileWorker Lean.Server.Snapshots
open LeanPrism (ensureTuiServer)
open LeanPrism.Generator (DagContext)
open LeanPrism.SemanticTableau (DiagnosticsArray)

deriving instance FromJson for Lsp.DocumentHighlightKind
deriving instance FromJson for Lsp.DocumentHighlight

namespace LeanPrism

/-- Cached cursor position for rebroadcasting after edits. -/
initialize lastCursorRef : IO.Ref (Option (String × Lsp.Position)) ← IO.mkRef none

/-! ## RPC Types -/

structure GetProofDagParams where
  textDocument : TextDocumentIdentifier
  position     : Lsp.Position
  deriving FromJson, ToJson

structure GetProofDagResult where
  dag : GenericDag
  version  : Nat := 5
  deriving FromJson, ToJson

/-! ## RPC Handler -/

/-- Convert InteractiveDiagnostic to our DiagnosticInfo format.
    Uses `toDiagnostic` to strip interactive elements from the message. -/
def convertDiagnostic (diag : Widget.InteractiveDiagnostic) : LeanPrism.DiagnosticInfo :=
  let plainDiag := diag.toDiagnostic
  let sev : LeanPrism.DiagnosticSeverity := match diag.severity? with
    | some .error => .error
    | some .warning => .warning
    | _ => .info
  { message := plainDiag.message, severity := sev }

/-- Get all diagnostics from the document's accumulated diagnostics.
    In Lean 4.28, the FileWorker accumulates all diagnostics in `diagnosticsRef`
    regardless of which snapshot they originate from. -/
def collectAllDiagnostics (doc : EditableDocument) : IO DiagnosticsArray := do
  let interactiveDiags ← doc.diagnosticsRef.get
  return interactiveDiags.map fun diag =>
    let info := convertDiagnostic diag
    (diag.range, info)

/-- Compute DAG from a snapshot using the shared Generator dispatch. -/
def computeDag (snap : Snapshot) (position : Lsp.Position) : RequestM (Option GenericDag) := do
  let doc ← RequestM.readDoc
  let uri := doc.meta.uri
  let ctx : DagContext := { fileMap := doc.meta.text, fileUri := uri }
  let diagnostics ← collectAllDiagnostics doc
  Generator.computeDag snap.infoTree position ctx diagnostics

@[server_rpc_method]
def getProofDag (params : GetProofDagParams) : RequestM (RequestTask GetProofDagResult) := do
  RequestM.withWaitFindSnapAtPos params.position fun snap => do
    match ← computeDag snap params.position with
    | some dag => return { dag }
    | none => return { dag := { displayStyle := .proof, nodes := #[], metadata := Json.mkObj [] } }

builtin_initialize
  Lean.Server.registerBuiltinRpcProcedure
    `LeanPrism.getProofDag GetProofDagParams GetProofDagResult getProofDag

/-! ## DAG Broadcasting

Chain onto textDocument/hover to compute and broadcast DAG to TUI clients.
This uses the same worker that already has elaboration cached, avoiding redundant work.
-/

/-- Broadcast DAG to TUI server. -/
def broadcastDag (srv : TcpServer) (uri : String) (position : Lsp.Position)
    (dag : Option GenericDag) : IO Unit :=
  srv.broadcast (.dag (uri := uri) (position := position) (dag := dag))

/-- Compute and broadcast proof DAG at the given cursor position.

Emits `FileFocused` on every call because Lean's server architecture doesn't support
custom notification handlers (they're hardcoded in FileWorker.lean). -/
def broadcastGraphAtPosition (position: Lsp.Position) : RequestM (RequestTask Unit) := do
  let doc ← RequestM.readDoc
  let uri := doc.meta.uri
  lastCursorRef.set (some (uri, position))
  let some srv ← ensureTuiServer (some (toString uri)) | return .pure ()

  -- Broadcast file focus notification (allows TUI to immediately switch files)
  -- This is emitted on every hover since we can't hook into textDocument/didFocus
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
    let dag ← computeDag snap position
    broadcastDag srv uri position dag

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

/-- Rebroadcast proof DAG at cached cursor position after document changes. -/
def rebroadcastAtLastPosition : RequestM (RequestTask Unit) := do
  let some (uri, position) ← lastCursorRef.get | return .pure ()
  let doc ← RequestM.readDoc
  if doc.meta.uri != uri then return .pure ()
  let some srv ← ensureTuiServer (some (toString uri)) | return .pure ()
  RequestM.withWaitFindSnapAtPos position fun snap => do
    let dag ← computeDag snap position
    broadcastDag srv uri position dag

builtin_initialize
  Lean.Server.chainLspRequestHandler "textDocument/documentColor"
    Lsp.DocumentColorParams (Array Lsp.ColorInformation)
    fun _ prevTask => do
      let _ ← rebroadcastAtLastPosition
      return prevTask

end LeanPrism
