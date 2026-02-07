import Lean
import Lean.Meta.Basic
import LeanPrism.Protocol
import LeanPrism.SearchExpression
import LeanPrism.NameUtils
import LeanPrism.EffectFlow.Traverse
import LeanPrism.SemanticTableau.Builder

open Lean Elab Server Meta
open LeanPrism (getBlockName getBlockKind)
open LeanPrism.SearchExpression (CollectedTerm collectTerms collectTermsAndPositions findOutermostTerm extractFunctionParams ppExprStr)
open LeanPrism.EffectFlow
open LeanPrism.SemanticTableau (DiagnosticsArray extractDiagnosticsForRange)
open LeanPrism.SemanticTableau.InfoTreeParser (SourceRange)

namespace LeanPrism.EffectFlow

def effectNodeToGraphNode (node : EffectNode) (ppCtx : PPContext) (text : FileMap)
    (diagnostics : DiagnosticsArray := #[]) : IO GraphNode := do
  let nodePpCtx := { ppCtx with lctx := node.lctx }
  -- Try to extract source text from FileMap using position range, fall back to pretty-printing
  let exprStr ← match node.position, node.endPosition with
    | some startOff, some endOff =>
      -- Extract original source text from the file using String.Pos.Raw
      let sourceText := String.Pos.Raw.extract text.source ⟨startOff⟩ ⟨endOff⟩
      -- Use source text if non-empty, otherwise fall back to pretty-printing
      if sourceText.trimAscii.isEmpty then
        ppExprStr nodePpCtx node.displayExpr
      else
        pure sourceText.trimAscii.toString
    | _, _ =>
      -- No position info, fall back to pretty-printing
      ppExprStr nodePpCtx node.displayExpr
  let baseMetadata : List (String × Json) := [
    ("forward", Json.str node.forward),
    ("backward", Json.str node.backward),
    ("stateEffect", Json.str node.stateEffect),
    ("fromUnfolding", Json.bool node.fromUnfolding)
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
           metadata := Json.mkObj (baseMetadata ++ extraMetadata),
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
    (diagnostics : DiagnosticsArray := #[]) : IO (Option GenericDag) := do
  let rules ← registry.getRules
  let (terms, allPositions) := collectTermsAndPositions infoTree
  let some term := findOutermostTerm terms text position (LeanPrism.anyRuleApplies rules ·)
    | return none

  let lctx := term.termInfo.lctx.sanitizeNames.run' {options := {}}
  let ppCtx := term.ctx.toPPContext lctx
  let (nodes, definitionType) ← term.ctx.runMetaM lctx do
    let nodes ← analyze term.termInfo.expr lctx allPositions
    let ty ← Meta.inferType term.termInfo.expr
    let tyStr ← ppExprStr ppCtx ty
    return (nodes, some (AnnotatedTextTree.plain tyStr))

  if nodes.isEmpty then return none

  let graphNodes ← nodes.mapM fun node => effectNodeToGraphNode node ppCtx text diagnostics
  return some {
    displayStyle := .effectflow
    blockName := getBlockName infoTree
    blockKind := getBlockKind infoTree
    blockOutput := definitionType
    blockInput := ← extractFunctionParams ppCtx lctx
    nodes := graphNodes
    rootNodeId := (nodes.find? fun n => n.parent.isNone).map (·.id)
    currentNodeId := findCurrentNode nodes position text
    orphans := #[]
    metadata := Json.mkObj []
  }

end LeanPrism.EffectFlow
