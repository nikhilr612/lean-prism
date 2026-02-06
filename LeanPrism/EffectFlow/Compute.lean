import Lean
import Lean.Meta.Basic
import LeanPrism.Protocol
import LeanPrism.SearchExpression
import LeanPrism.NameUtils
import LeanPrism.EffectFlow.Traverse

open Lean Elab Server Meta
open LeanPrism (getBlockName getBlockKind)
open LeanPrism.SearchExpression (CollectedTerm collectTerms collectTermsAndPositions findOutermostTerm extractFunctionParams ppExprStr)
open LeanPrism.EffectFlow

namespace LeanPrism.EffectFlow

def effectNodeToGraphNode (node : EffectNode) (ppCtx : PPContext) (text : FileMap)
    : IO GraphNode := do
  let nodePpCtx := { ppCtx with lctx := node.lctx }
  let exprStr ← ppExprStr nodePpCtx node.displayExpr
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
  return { id := node.id, content := .plain exprStr, kind := node.kind,
           position := position.getD ⟨0, 0⟩, edges, parent := node.parent, depth := node.depth,
           metadata := Json.mkObj (baseMetadata ++ extraMetadata) }

def isMonadicExpr (e : Expr) : Bool :=
  isMonadBind e || isStateGet e || isStatePut e || isStateModify e || isThrow e || isCatch e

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
    : IO (Option GenericDag) := do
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

  let graphNodes ← nodes.mapM fun node => effectNodeToGraphNode node ppCtx text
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
