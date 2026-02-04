import Lean
import Lean.Server.FileWorker
import Lean.Server.Watchdog
import Lean.Server.Requests
import LeanDag.Protocol
import LeanDag.TcpServer
import LeanDag.SemanticTableau
import LeanDag.Logging
import LeanDag.DataFlow.Compute
import LeanDag.EffectFlow.Compute

open Lean Elab Server Lsp JsonRpc
open Lean.Server.FileWorker Lean.Server.Snapshots
open LeanDag (getDefinitionName ensureTuiServer)
open LeanDag.SemanticTableau.InfoTreeParser
open LeanDag.DataFlow (computeFunctionalDag isTermModeTree)

namespace LeanDag

/-! ## Cursor State -/

/-- Cached cursor position for rebroadcasting after edits. -/
builtin_initialize lastCursorRef : IO.Ref (Option (String × Lsp.Position)) ← IO.mkRef none

/-! ## Server Request Emitter for Navigation -/

/-- Type alias for server request emitter function. -/
abbrev ServerRequestEmitterFn := String → Json → BaseIO (ServerTask (ServerRequestResponse Json))

/-- Global reference to the server request emitter (captured from RequestM context). -/
builtin_initialize serverRequestEmitterRef : IO.Ref (Option ServerRequestEmitterFn) ← IO.mkRef none

/-- ShowDocumentParams for window/showDocument request. -/
structure ShowDocumentParams where
  uri : String
  external : Option Bool := none
  takeFocus : Option Bool := some true
  selection : Option Lsp.Range := none
  deriving ToJson, FromJson

/-- Send a showDocument request to the editor. -/
def sendShowDocument (uri : String) (line : Nat) (character : Nat) : IO Unit := do
  logToFile s!"sendShowDocument: uri={uri} line={line} char={character}"
  match ← serverRequestEmitterRef.get with
  | some emitter =>
    let range : Lsp.Range := {
      start := { line := line, character := character }
      «end» := { line := line, character := character }
    }
    let params : ShowDocumentParams := {
      uri := uri
      takeFocus := some true
      selection := some range
    }
    let _ ← emitter "window/showDocument" (toJson params)
    logToFile "showDocument request sent"
  | none =>
    logToFile "No server request emitter available"

/-! ## RPC Types -/

structure GetProofDagParams where
  textDocument : TextDocumentIdentifier
  position     : Lsp.Position
  deriving FromJson, ToJson

structure GetProofDagResult where
  dag : GenericDag
  version  : Nat := 5
  deriving FromJson, ToJson

/-! ## Proof DAG Computation -/

/-- Compute proof DAG from snapshot. -/
def computeProofDag (snap : Snapshot) (position : Lsp.Position) : RequestM (Option GenericDag) := do
  let some result ← parseInfoTree snap.infoTree | return none
  let definitionName := getDefinitionName snap.infoTree
  return some (LeanDag.SemanticTableau.GenericDag.buildProof result.steps position definitionName)

/-! ## RPC Handler -/

@[server_rpc_method]
def getProofDag (params : GetProofDagParams) : RequestM (RequestTask GetProofDagResult) := do
  RequestM.withWaitFindSnapAtPos params.position fun snap => do
    match ← computeProofDag snap params.position with
    | some dag => return { dag }
    | none => return { dag := { displayStyle := .proof, nodes := #[], metadata := Json.mkObj [] } }

/-! ## Standalone Binary Support -/

builtin_initialize
  Lean.Server.registerBuiltinRpcProcedure
    `LeanDag.getProofDag GetProofDagParams GetProofDagResult getProofDag

/-! ## Proof DAG Broadcasting

Chain onto textDocument/hover to compute and broadcast proof DAG to TUI clients.
This uses the same worker that already has elaboration cached, avoiding redundant work.
-/

/-- Classification of InfoTree for DAG dispatch. -/
inductive TreeKind
  | proof      -- Tactic-mode proof
  | effectflow -- Term-mode with monadic effects
  | dataflow   -- Pure term-mode (functional style)
  deriving Repr

/-- Classify an InfoTree to determine which DAG style to use. -/
def classifyTree (tree : InfoTree) : IO TreeKind := do
  if isTermModeTree tree then
    if ← EffectFlow.isEffectfulTree tree then return .effectflow else return .dataflow
  else
    return .proof

/-- Compute DAG based on tree classification. -/
def computeDagForKind (kind : TreeKind) (snap : Snapshot) (position : Lsp.Position)
    : RequestM (Option GenericDag) :=
  match kind with
  | .proof      => computeProofDag snap position
  | .effectflow => EffectFlow.computeEffectFlowDag snap position
  | .dataflow   => computeFunctionalDag snap position

/-- Broadcast DAG to TUI server with logging. -/
def broadcastDag (srv : TcpServer) (uri : String) (position : Lsp.Position)
    (dag : Option GenericDag) (kind : TreeKind) : IO Unit := do
  let kindName := match kind with
    | .proof => "proof" | .effectflow => "effectflow" | .dataflow => "dataflow"
  let nodeCount := dag.map (·.nodes.size) |>.getD 0
  logToFile s!"  broadcasting dag ({kindName}): nodes={nodeCount}"
  srv.broadcast (.dag (uri := uri) (position := position) (dag := dag))

/-- Rebroadcast proof DAG at cached cursor position after document changes. -/
def rebroadcastProofDag : RequestM (RequestTask Unit) := do
  let some (uri, position) ← lastCursorRef.get | return .pure ()
  let doc ← RequestM.readDoc
  -- Only rebroadcast if same document
  if doc.meta.uri != uri then return .pure ()

  let some srv ← ensureTuiServer (some (toString uri)) | return .pure ()

  RequestM.withWaitFindSnapAtPos position fun snap => do
    let kind ← classifyTree snap.infoTree
    let dag ← computeDagForKind kind snap position
    broadcastDag srv uri position dag kind

/-- Compute and broadcast proof DAG when hover request is received.

Note: We emit `FileFocused` here because Lean's server architecture doesn't support
custom notification handlers (they're hardcoded in FileWorker.lean). Some editors
send `textDocument/didFocus` when switching tabs, but we can't register a handler
for it. Instead, we emit `FileFocused` on every hover request, which effectively
signals file focus whenever the user interacts with a file. -/
def broadcastProofDagOnHover (params : Lsp.HoverParams) : RequestM (RequestTask Unit) := do
  let doc ← RequestM.readDoc
  let uri := doc.meta.uri
  let position := params.position

  -- Cache cursor position for rebroadcast after edits
  lastCursorRef.set (some (uri, position))

  -- Ensure TCP server is running and get reference
  let some srv ← ensureTuiServer (some (toString uri)) | return .pure ()

  -- Broadcast file focus notification (allows TUI to immediately switch files)
  -- This is emitted on every hover since we can't hook into textDocument/didFocus
  srv.broadcast (.fileFocused (uri := uri) (focused := true))

  -- Broadcast cursor position immediately
  let cursorInfo : EditorCursorPosition := { uri, position, method := "hover" }
  srv.broadcast (.cursor (uri := cursorInfo.uri) (position := cursorInfo.position) (method := cursorInfo.method))

  -- Capture the server request emitter if not already captured
  if (← serverRequestEmitterRef.get).isNone then
    let ctx ← read
    serverRequestEmitterRef.set (some ctx.serverRequestEmitter)
    setNavigateHandler fun navUri navPos => do
      sendShowDocument navUri navPos.line navPos.character
    logToFile "Captured serverRequestEmitter and set navigate handler"

  -- Compute and broadcast DAG using cached elaboration
  RequestM.withWaitFindSnapAtPos position fun snap => do
    let kind ← classifyTree snap.infoTree
    let dag ← computeDagForKind kind snap position
    broadcastDag srv uri position dag kind

builtin_initialize
  Lean.Server.chainLspRequestHandler "textDocument/hover" Lsp.HoverParams (Option Lsp.Hover)
    fun params prevTask => do
      let _ ← broadcastProofDagOnHover params
      return prevTask

/-- Chain onto documentColor request to rebroadcast after edits.
This request is sent by the editor after document changes. -/
builtin_initialize
  Lean.Server.chainLspRequestHandler "textDocument/documentColor"
    Lsp.DocumentColorParams (Array Lsp.ColorInformation)
    fun _ prevTask => do
      let _ ← rebroadcastProofDag
      return prevTask

builtin_initialize
  Lean.Server.chainLspRequestHandler "$/lean/plainGoal"
    Lsp.PlainGoalParams (Option Lsp.PlainGoal)
    fun _ prevTask => do
      let _ ← rebroadcastProofDag
      return prevTask

/-- Entry point for running as a watchdog process (standalone binary mode). -/
def watchdogMain (args : List String) : IO UInt32 :=
  Lean.Server.Watchdog.watchdogMain args

/-- Entry point for running as a worker process (standalone binary mode). -/
def workerMain (opts : Lean.Options := {}) : IO UInt32 :=
  Lean.Server.FileWorker.workerMain opts

end LeanDag
