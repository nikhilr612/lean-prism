import Lean
import Lean.Meta.Basic
import LeanDag.Protocol
import LeanDag.Graph
import LeanDag.NameUtils
import LeanDag.EffectFlow.Traverse

/-!
# Effect Flow DAG Builder

This module builds GenericDag structures from effect flow analysis results.
The output has display_style="effectflow" and includes forward/backward
interpretations in node metadata.
-/

open Lean Elab Server Meta
open LeanDag.Graph.MetaKey

namespace LeanDag.EffectFlow.Builder

/-! ## Binding Extraction -/

/-- Determine the binding kind from LocalDecl. -/
def bindingKindFromDecl (decl : LocalDecl) : BindingKind :=
  match decl.binderInfo with
  | .default => if decl.value?.isSome then .letBind else .funParam
  | .implicit | .strictImplicit => .funParam
  | .instImplicit => .funParam

/-- Format a local declaration to LocalBinding for the protocol. -/
def formatBinding (ppCtx : PPContext) (decl : LocalDecl) (_fileUri : String)
    : IO LocalBinding := do
  let typeStr := (← ppExprWithInfos ppCtx decl.type).fmt.pretty
  let valueStr ← decl.value?.mapM fun v => do pure (← ppExprWithInfos ppCtx v).fmt.pretty
  return {
    name := decl.userName.toString
    type := .plain typeStr
    value := valueStr.map AnnotatedTextTree.plain
    id := decl.fvarId.name.toString
    bindingKind := bindingKindFromDecl decl
    isImplicit := decl.binderInfo == .implicit || decl.binderInfo == .strictImplicit
    isInstance := decl.binderInfo == .instImplicit
    navigationLocations := none
  }

/-- Extract function parameters from LocalContext. -/
def extractInitialContext (ppCtx : PPContext) (lctx : LocalContext) (fileUri : String)
    : IO (Array LocalBinding) := do
  let mut bindings : Array LocalBinding := #[]
  for decl in lctx do
    if decl.isAuxDecl || decl.isImplementationDetail then continue
    let binding ← formatBinding ppCtx decl fileUri
    -- Only include function parameters (not let bindings)
    if binding.bindingKind == .funParam then
      bindings := bindings.push binding
  return bindings

/-! ## Node Conversion -/

/-- Convert an EffectNode to a protocol GraphNode. -/
def effectNodeToGraphNode (node : EffectNode) (ppCtx : PPContext) (text : FileMap)
    : IO GraphNode := do
  -- Pretty-print the main expression
  let exprStr := (← ppExprWithInfos ppCtx node.expr).fmt.pretty

  -- Build metadata with Aeneas-style forward/backward interpretations
  -- Priority: use pretty-printed expression if available, else symbolic description
  let fwdStr := if node.forwardOutput.isEmpty then node.forwardDesc else node.forwardOutput
  let bwdStr := if node.givenBack.isEmpty then node.backwardDesc else node.givenBack

  let baseMetadata : List (String × Json) := [
    -- Main forward/backward for display
    (forward, Json.str fwdStr),
    (backward, Json.str bwdStr),
    -- Additional Aeneas-style metadata
    ("stateEffect", Json.str node.stateEffect),
    ("forwardOutput", Json.str node.forwardOutput),
    ("givenBack", Json.str node.givenBack),
    ("forwardDesc", Json.str node.forwardDesc),
    ("backwardDesc", Json.str node.backwardDesc)
  ]
  let extraMetadata := node.extraMetadata.map fun (k, v) => (k, Json.str v)
  let metadata := Json.mkObj (baseMetadata ++ extraMetadata)

  -- Convert children to edges
  let edges := node.children.map fun (childId, edgeKind, edgeLabel) =>
    { target := childId
      label := edgeLabel
      kind := some edgeKind
      attributes := Json.mkObj [] : GraphEdge }

  -- Convert position
  let position := node.position.map fun byteOffset =>
    text.utf8PosToLspPos ⟨byteOffset⟩

  return {
    id := node.id
    content := .plain exprStr
    kind := node.kind
    position := position.getD ⟨0, 0⟩
    edges := edges
    parent := node.parent
    depth := node.depth
    metadata := metadata
  }

/-! ## DAG Building -/

/-- Build a GenericDag from effect analysis results. -/
def buildEffectDag (nodes : Array EffectNode) (ppCtx : PPContext) (text : FileMap)
    (definitionName : Option String) (definitionType : Option AnnotatedTextTree)
    (initialContext : Array LocalBinding) (_position : Lsp.Position)
    : IO GenericDag := do
  -- Convert all nodes
  let graphNodes ← nodes.mapM fun node => effectNodeToGraphNode node ppCtx text

  -- Find root node (first node with no parent)
  let rootNodeId := nodes.findIdx? fun n => n.parent.isNone

  -- Find current node (closest to cursor position)
  -- For now, just use the last node
  let currentNodeId := if nodes.isEmpty then none else some (nodes.size - 1)

  return {
    displayStyle := .effectflow
    definitionName := definitionName
    definitionType := definitionType
    initialContext := initialContext
    nodes := graphNodes
    rootNodeId := rootNodeId
    currentNodeId := currentNodeId
    orphans := #[]
    metadata := Json.mkObj []
  }

/-! ## Main Entry Point -/

/-- Check if an InfoTree contains effectful monadic code.
    Returns true if there are significant effect expressions. -/
def isEffectfulTree (infoTree : InfoTree) : Bool :=
  infoTree.foldInfo (init := false) fun _ info acc =>
    match info with
    | .ofTermInfo termInfo => acc || isSignificantEffectExpr termInfo.expr
    | _ => acc

/-- Compute effect flow DAG from a snapshot and position.
    Returns None if not effectful code or analysis fails. -/
def computeEffectFlowDag (snap : Snapshots.Snapshot) (position : Lsp.Position)
    : RequestM (Option GenericDag) := do
  let doc ← RequestM.readDoc
  let text := doc.meta.text
  let fileUri := doc.meta.uri

  -- Check if this contains effectful code
  unless isEffectfulTree snap.infoTree do
    return none

  -- Find the relevant TermInfo at the cursor position
  let termInfo? := snap.infoTree.foldInfo (init := none) fun ctx info acc =>
    match info with
    | .ofTermInfo termInfo =>
      if isSignificantEffectExpr termInfo.expr then
        match info.pos? with
        | some pos =>
          let lspPos := text.utf8PosToLspPos pos
          -- Check if cursor is near this expression
          if lspPos.line <= position.line then
            some (ctx, termInfo)
          else acc
        | none => acc
      else acc
    | _ => acc

  let some (ctx, termInfo) := termInfo?
    | return none

  -- Analyze the expression
  let lctx := termInfo.lctx.sanitizeNames.run' {options := {}}
  let nodes ← ctx.runMetaM lctx do
    analyze termInfo.expr lctx

  if nodes.isEmpty then
    return none

  -- Get definition name from InfoTree
  let definitionName := getDefinitionName snap.infoTree

  -- Build the DAG with context
  let ppCtx := ctx.toPPContext lctx

  -- Extract initial context (function parameters)
  let initialContext ← extractInitialContext ppCtx lctx fileUri

  -- Get the definition type (the type of the monadic computation)
  let definitionType ← ctx.runMetaM lctx do
    let ty ← Meta.inferType termInfo.expr
    let tyStr := (← ppExprWithInfos ppCtx ty).fmt.pretty
    return some (AnnotatedTextTree.plain tyStr)

  let dag ← buildEffectDag nodes ppCtx text definitionName definitionType initialContext position

  return some dag

end LeanDag.EffectFlow.Builder
