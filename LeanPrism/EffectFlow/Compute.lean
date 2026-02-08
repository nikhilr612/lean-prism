import Lean
import Lean.Meta.Basic
import LeanPrism.Protocol
import LeanPrism.SearchExpression
import LeanPrism.NameUtils
import LeanPrism.EffectFlow.Traverse
import LeanPrism.SemanticTableau.Builder
import LeanPrism.SemanticTableau.DiffComputation

open Lean Elab Server Meta
open LeanPrism (getBlockName getBlockKind)
open LeanPrism.SearchExpression (CollectedTerm collectTerms collectTermsAndPositions findOutermostTerm extractFunctionParams ppExprStr buildBinderCache NavigationContext)
open LeanPrism.EffectFlow
open LeanPrism.SemanticTableau (DiagnosticsArray extractDiagnosticsForRange diffRichText)
open LeanPrism.SemanticTableau.InfoTreeParser (SourceRange)

namespace LeanPrism.EffectFlow

def diffBindingsByKey (parent child : Array LocalBinding) : Array LocalBinding :=
  let parentByName := parent.foldl (init := ({} : Std.HashMap String LocalBinding)) fun m b =>
    m.insert b.name b
  let childNames := Std.HashSet.ofArray (child.map (·.name))
  let updated := child.map fun b =>
    match parentByName.get? b.name with
    | some pb => { b with type := diffRichText pb.type b.type }
    | none => { b with type := b.type.withDiff .added }
  let removed := parent.filterMap fun b =>
    if childNames.contains b.name then none
    else some { b with type := b.type.withDiff .removed }
  updated ++ removed

def effectNodeToGraphNode (nodes : Array EffectNode) (node : EffectNode) (ppCtx : PPContext)
    (text : FileMap) (diagnostics : DiagnosticsArray := #[]) : IO GraphNode := do
  let nodePpCtx := { ppCtx with lctx := node.lctx }
  -- Try to extract source text from FileMap using position range, fall back to pretty-printing
  let exprStr ← match node.position, node.endPosition with
    | some startOff, some endOff =>
      let sourceText := String.Pos.Raw.extract text.source ⟨startOff⟩ ⟨endOff⟩
      if sourceText.trimAscii.isEmpty then
        ppExprStr nodePpCtx node.displayExpr
      else
        pure sourceText.trimAscii.toString
    | _, _ =>
      ppExprStr nodePpCtx node.displayExpr

  -- Get parent's bindings for comparison
  let parentBindings := node.parent.bind (fun pid => nodes.find? (·.id == pid))
    |>.map (·.bindings) |>.getD #[]
  let diffedBindings := diffBindingsByKey parentBindings node.bindings

  let baseMetadata : List (String × Json) := [
    ("forward", Json.str node.forward),
    ("backward", Json.str node.backward),
    ("stateEffect", Json.str node.stateEffect),
    ("fromUnfolding", Json.bool node.fromUnfolding)
  ]
  let bindingMetadata : List (String × Json) := [
    ("bindings", toJson diffedBindings)
  ]
  let extraMetadata := node.extraMetadata.map fun (k, v) => (k, Json.str v)
  let edges := node.children.map fun (childId, edgeKind, edgeLabel) =>
    let strength : Nat := match edgeKind with
      | "data_flow" => 1
      | "continuation" => 3
      | "error_propagation" => 2
      | "control_flow" => 2
      | _ => 1
    { target := childId, label := edgeLabel, kind := some edgeKind,
      strength := some strength, attributes := Json.mkObj [] : GraphEdge }
  let position := node.position.map fun byteOffset => text.utf8PosToLspPos ⟨byteOffset⟩
  let lspPos := position.getD ⟨0, 0⟩
  -- Extract diagnostics for this node's position (use single line as source range)
  let nodeRange : SourceRange := { start := lspPos, stop := lspPos }
  let mut nodeDiagnostics := extractDiagnosticsForRange diagnostics nodeRange
  -- Add synthetic diagnostic for nodes that call erroring definitions
  if node.extraMetadata.any (·.1 == "hasDefinitionError") then
    nodeDiagnostics := nodeDiagnostics.push {
      severity := .error
      message := "Definition contains errors"
    }
  return { id := node.id, content := .plain exprStr, kind := node.kind,
           position := lspPos, edges, parent := node.parent, depth := node.depth,
           metadata := Json.mkObj (baseMetadata ++ bindingMetadata ++ extraMetadata),
           diagnostics := nodeDiagnostics }

def isMonadicExpr (e : Expr) : Bool :=
  isMonadBind e || isStateGet e || isStatePut e || isStateModify e || isThrow e || isCatch e

/-- Check if tree contains monadic expressions at the cursor position.
    This is position-aware to prevent misclassification when only part of
    a file uses monadic expressions. -/
def isEffectfulAtPosition (tree : InfoTree) (fileMap : FileMap) (position : Lsp.Position) : Bool :=
  let terms := collectTerms tree
  terms.any fun t =>
    if !isMonadicExpr t.termInfo.expr then false
    else
      -- Check if this term's position overlaps with cursor
      match t.startPos, t.endPos with
      | some startPos, some endPos =>
        let startLsp := fileMap.utf8PosToLspPos startPos
        let endLsp := fileMap.utf8PosToLspPos endPos
        startLsp.line <= position.line && endLsp.line >= position.line
      | some startPos, none =>
        let startLsp := fileMap.utf8PosToLspPos startPos
        startLsp.line <= position.line
      | none, some endPos =>
        let endLsp := fileMap.utf8PosToLspPos endPos
        endLsp.line >= position.line
      | none, none => false

/-- Check if tree contains any monadic expressions (tree-wide, not position-aware).
    Prefer `isEffectfulAtPosition` for classification to avoid misclassification. -/
def isEffectfulTree (infoTree : InfoTree) : Bool :=
  (collectTerms infoTree).any fun t => isMonadicExpr t.termInfo.expr

def findCurrentNode (nodes : Array EffectNode) (position : Lsp.Position) (text : FileMap)
    : Option Nat :=
  let best := nodes.foldl (init := none) fun best node =>
    match node.position with
    | some byteOffset =>
      let lspPos := text.utf8PosToLspPos ⟨byteOffset⟩
      if lspPos.line <= position.line then
        match best with
        | some (_, bestLine) => if lspPos.line >= bestLine then some (node.id, lspPos.line) else best
        | none => some (node.id, lspPos.line)
      else best
    | none => best
  best.map (·.1)

def computeEffectFlowDagPure (infoTree : InfoTree) (position : Lsp.Position) (text : FileMap)
    (fileUri : String := "") (diagnostics : DiagnosticsArray := #[]) : IO (Option GenericDag) := do
  let rules ← registry.getRules
  let (terms, allPositions) := collectTermsAndPositions infoTree
  let some term := findOutermostTerm terms text position (LeanPrism.anyRuleApplies rules ·)
    | return none

  let binderCache := buildBinderCache infoTree text
  let nav : NavigationContext := { binderCache, fileUri }

  let lctx := term.termInfo.lctx.sanitizeNames.run' {options := {}}
  let ppCtx := term.ctx.toPPContext lctx
  let (nodes, definitionType) ← term.ctx.runMetaM lctx do
    let nodes ← analyze term.termInfo.expr lctx ppCtx nav allPositions
    let ty ← Meta.inferType term.termInfo.expr
    let tyStr ← ppExprStr ppCtx ty
    return (nodes, some (RichText.plain tyStr))

  if nodes.isEmpty then return none

  let graphNodes ← nodes.mapM fun node => effectNodeToGraphNode nodes node ppCtx text diagnostics
  return some {
    displayStyle := .effectflow
    blockName := getBlockName infoTree
    blockKind := getBlockKind infoTree
    blockOutput := definitionType
    blockInput := ← extractFunctionParams ppCtx lctx nav
    nodes := graphNodes
    rootNodeId := (nodes.find? fun n => n.parent.isNone).map (·.id)
    currentNodeId := findCurrentNode nodes position text
    orphans := #[]
    metadata := Json.mkObj []
  }

end LeanPrism.EffectFlow
