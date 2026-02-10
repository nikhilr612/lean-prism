import Lean
import Lean.Util.Sorry
import Lean.Meta.Basic
import LeanPrism.Protocol
import LeanPrism.SearchExpression
import LeanPrism.NameUtils
import LeanPrism.EffectFlow.EffectNodeTypes
import LeanPrism.EffectFlow.MonadEffectRules
import LeanPrism.EffectFlow.SourcePositionMapping
import LeanPrism.SemanticTableau.Builder
import LeanPrism.SemanticTableau.DiffComputation

open Lean Meta Elab Server
open LeanPrism (getBlockNameFromContext getBlockKind)
open LeanPrism.SearchExpression (CollectedTerm collectTerms collectTermsPositionsAndBinders findOutermostTerm extractFunctionParams ppExprStr NavigationContext formatLocalBinding)
open LeanPrism.EffectFlow
open LeanPrism.SemanticTableau (DiagnosticsArray extractDiagnosticsForRange diffRichText)
open LeanPrism.SemanticTableau.InfoTreeParser (SourceRange)

namespace LeanPrism.EffectFlow

def formatBindingsForNode (lctx : LocalContext) (ppCtx : PPContext)
    (nav : NavigationContext) : IO (Array LocalBinding) :=
  lctx.foldrM (init := #[]) fun decl acc => do
    if LocalDecl.isDisplayable decl then
      return #[← formatLocalBinding ppCtx decl nav] ++ acc
    else return acc

partial def analyzeExpr (e : Expr) (lctx : LocalContext) (ppCtx : PPContext)
    (nav : NavigationContext) (parentId : Option Nat := none)
    (stx? : Option Syntax := none)
    : TraverseM (Option Nat) := do
  let state ← get
  if state.depth >= state.maxDepth then return none

  let applicableRules ← registry.findApplicableRules e
  let mut result? : Option AnalyzeResult := none
  for rule in applicableRules do
    if let some r ← rule.run e lctx stx? then
      result? := some r
      break
  match result? with
  | some result =>
    let posStx := result.nodeSyntax.orElse fun _ => stx?
    let sourcePos := posStx.bind fun stx =>
      match stx.getPos?, stx.getTailPos? with
      | some start, endOpt => some (start.byteIdx, endOpt.map (·.byteIdx))
      | none, _ => none
    createNode e lctx parentId result sourcePos
  | none => defaultRecurse e lctx parentId stx?

where
  createNode (e : Expr) (lctx : LocalContext) (parentId : Option Nat) (result : AnalyzeResult)
      (sourcePos : Option (Nat × Option Nat)) : TraverseM (Option Nat) := do
    let state ← get
    let nodeId := state.nextId
    let displayExpr := result.displayExpr.getD e

    modify fun s => { s with
      nextId := s.nextId + 1
      depth := s.depth + 1
    }

    let childRefs ← result.children.foldlM (init := #[]) fun acc child => do
      match ← analyzeExpr child.expr lctx ppCtx nav (some nodeId) child.stx with
      | some childId => pure (acc.push { childId, edgeKind := child.edgeKind, edgeLabel := child.edgeLabel : ChildRef })
      | none => pure acc

    modify fun s => { s with depth := s.depth - 1 }

    let nodePpCtx := { ppCtx with lctx }
    let bindings ← formatBindingsForNode lctx nodePpCtx nav

    let forwards := result.forward.map (fun v => #[{ kind := result.kind, value := v : EffectValue }]) |>.getD #[]
    let forwardExprs := result.forwardExpr.map (fun ex => #[{ kind := result.kind, expr := ex, lctx : DeferredEffect }]) |>.getD #[]
    let backwardExprs := result.backwardExpr.map (fun ex => #[{ kind := result.kind, expr := ex, lctx : DeferredEffect }]) |>.getD #[]

    let node : EffectNode := {
      id := nodeId, expr := e, displayExpr, lctx
      bindings, kind := result.kind
      forwards, forwardExprs, backwardExprs
      children := childRefs, parent := parentId, depth := state.depth
      position := sourcePos.map Prod.fst
      endPosition := sourcePos.bind Prod.snd
      extraMetadata := result.extraMetadata
    }
    modify fun s => { s with nodes := s.nodes.push node }
    return some nodeId

  tryUnfold (e : Expr) (lctx : LocalContext) (parentId : Option Nat)
      (stx? : Option Syntax) : TraverseM (Option Nat) := do
    let state ← get
    let some (name, us) := e.getAppFn.constName?.map (·, e.getAppFn.constLevels!) | return none
    if name.isAnonymous || name.isNum || name.hasMacroScopes then return none
    if state.unfoldedNames.contains name then return none

    let some (.defnInfo val) := (← getEnv).find? name | return none
    let body := (val.value.instantiateLevelParams val.levelParams us).beta e.getAppArgs
    if body.hasSorry then
      let sourcePos := stx?.bind fun stx =>
        match stx.getPos?, stx.getTailPos? with
        | some start, endOpt => some (start.byteIdx, endOpt.map (·.byteIdx))
        | none, _ => none
      let errorResult : AnalyzeResult := {
        kind := "effectBind"
        displayExpr := some e
        extraMetadata := [("hasDefinitionError", "true")]
      }
      return ← createNode e lctx parentId errorResult sourcePos
    modify fun s => { s with unfoldedNames := s.unfoldedNames.insert name }
    let result ← analyzeExpr body lctx ppCtx nav parentId stx?
    modify fun s => { s with unfoldedNames := s.unfoldedNames.erase name }
    return result

  defaultRecurse (e : Expr) (lctx : LocalContext) (parentId : Option Nat)
      (stx? : Option Syntax) : TraverseM (Option Nat) := do
    match e with
    | .app _ _ =>
      if let some result := ← tryUnfold e lctx parentId stx? then return some result
      let fnId? ← analyzeExpr e.getAppFn lctx ppCtx nav parentId stx?
      let mut firstArgId? : Option Nat := none
      for arg in e.getAppArgs do
        if let some id := ← analyzeExpr arg lctx ppCtx nav parentId stx? then
          if firstArgId?.isNone then firstArgId? := some id
      return firstArgId?.orElse (fun () => fnId?)

    | .const .. => tryUnfold e lctx parentId stx?

    | .lam name ty body bi =>
      let fvarId ← mkFreshFVarId
      let lctx' := lctx.mkLocalDecl fvarId name ty bi
      modify fun s => { s with depth := s.depth + 1 }
      let result ← analyzeExpr (body.instantiate1 (.fvar fvarId)) lctx' ppCtx nav parentId stx?
      modify fun s => { s with depth := s.depth - 1 }
      return result

    | .letE name ty value body _ =>
      let _ ← analyzeExpr value lctx ppCtx nav parentId stx?
      let fvarId ← mkFreshFVarId
      let lctx' := lctx.mkLetDecl fvarId name ty value
      modify fun s => { s with depth := s.depth + 1 }
      let result ← analyzeExpr (body.instantiate1 (.fvar fvarId)) lctx' ppCtx nav parentId stx?
      modify fun s => { s with depth := s.depth - 1 }
      return result

    | .mdata _ inner => analyzeExpr inner lctx ppCtx nav parentId stx?
    | _ => return none

partial def collectAllDescendantBackwards (nodes : Array EffectNode) (nodeId : Nat)
    (visited : Std.HashSet Nat := {}) : Array DeferredEffect :=
  if visited.contains nodeId then #[]
  else
    let visited' := visited.insert nodeId
    match nodes.find? (·.id == nodeId) with
    | none => #[]
    | some node =>
      let childEffects := node.children.foldl (init := #[]) fun bwds child =>
        bwds ++ collectAllDescendantBackwards nodes child.childId visited'
      node.backwardExprs ++ childEffects

partial def collectExpandBackwards (nodes : Array EffectNode) (nodeId : Nat)
    (visited : Std.HashSet Nat := {}) : Array DeferredEffect :=
  if visited.contains nodeId then #[]
  else
    let visited' := visited.insert nodeId
    match nodes.find? (·.id == nodeId) with
    | none => #[]
    | some node =>
      let expandChildren := node.children.filter fun c => c.edgeLabel == some "expand"
      expandChildren.foldl (init := #[]) fun bwds child =>
        bwds ++ collectAllDescendantBackwards nodes child.childId visited'

def aggregateEffects (nodes : Array EffectNode) : Array EffectNode :=
  nodes.map fun node =>
    let bwds := collectExpandBackwards nodes node.id
    { node with backwardExprs := node.backwardExprs ++ bwds }

def analyze (e : Expr) (lctx : LocalContext) (ppCtx : PPContext)
    (nav : NavigationContext) (stx? : Option Syntax := none)
    : MetaM (Array EffectNode) := do
  let (_, state) ← analyzeExpr e lctx ppCtx nav none stx? |>.run {}
  return aggregateEffects state.nodes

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

def ppDeferredEffect (ppCtx : PPContext) (eff : DeferredEffect) : IO EffectValue := do
  let effPpCtx := { ppCtx with lctx := eff.lctx }
  let valueStr ← ppExprStr effPpCtx eff.expr
  pure { kind := eff.kind, value := valueStr }

def effectNodeToGraphNode (nodes : Array EffectNode) (node : EffectNode) (ppCtx : PPContext)
    (text : FileMap) (diagnostics : DiagnosticsArray := #[]) : IO GraphNode := do
  let nodePpCtx := { ppCtx with lctx := node.lctx }
  let exprStr ← match node.position, node.endPosition with
    | some startOff, some endOff =>
      let sourceText := String.Pos.Raw.extract text.source ⟨startOff⟩ ⟨endOff⟩
      if sourceText.trimAscii.isEmpty then
        ppExprStr nodePpCtx node.displayExpr
      else
        pure sourceText.trimAscii.toString
    | _, _ =>
      ppExprStr nodePpCtx node.displayExpr

  let parentBindings := node.parent.bind (fun pid => nodes.find? (·.id == pid))
    |>.map (·.bindings) |>.getD #[]
  let diffedBindings := diffBindingsByKey parentBindings node.bindings

  let ppForwards ← node.forwardExprs.mapM (ppDeferredEffect nodePpCtx)
  let allForwards := node.forwards ++ ppForwards
  let backwards ← node.backwardExprs.mapM (ppDeferredEffect nodePpCtx)
  let baseMetadata : List (String × Json) :=
    (if allForwards.isEmpty then [] else [("forwards", toJson allForwards)]) ++
    (if backwards.isEmpty then [] else [("backwards", toJson backwards)])
  let bindingMetadata : List (String × Json) := [
    ("bindings", toJson diffedBindings)
  ]
  let extraMetadata := node.extraMetadata.map fun (k, v) => (k, Json.str v)
  let edges := node.children.map fun child =>
    let strength : Nat := match child.edgeKind with
      | "data_flow" => 1
      | "continuation" => 3
      | "error_propagation" => 2
      | "control_flow" => 2
      | _ => 1
    { target := child.childId, label := child.edgeLabel, kind := some child.edgeKind,
      strength := some strength, attributes := Json.mkObj [] : GraphEdge }
  let position := node.position.map fun byteOffset => text.utf8PosToLspPos ⟨byteOffset⟩
  let lspPos := position.getD ⟨0, 0⟩
  let lspEndPos := node.endPosition.map fun byteOffset => text.utf8PosToLspPos ⟨byteOffset⟩
  let nodeRange : SourceRange := match position, lspEndPos with
    | some start, some stop => { start, stop }
    | some start, none => { start, stop := start }
    | _, _ => { start := lspPos, stop := lspPos }
  let mut nodeDiagnostics := extractDiagnosticsForRange diagnostics nodeRange
  if node.extraMetadata.any (·.1 == "hasDefinitionError") then
    nodeDiagnostics := nodeDiagnostics.push {
      severity := .error
      message := "Definition contains errors"
    }
  return { id := node.id, content := .plain exprStr, kind := node.kind,
           position := lspPos, endPosition := lspEndPos, edges, parent := node.parent, depth := node.depth,
           metadata := Json.mkObj (baseMetadata ++ bindingMetadata ++ extraMetadata),
           diagnostics := nodeDiagnostics }

def isEffectfulTree (infoTree : InfoTree) : Bool :=
  (collectTerms infoTree).any fun t => isMonadicExpr t.termInfo.expr

def computeEffectFlowDagPure (infoTree : InfoTree) (position : Lsp.Position) (text : FileMap)
    (fileUri : String := "") (diagnostics : DiagnosticsArray := #[]) : IO (Option GenericDag) := do
  let rules ← registry.getRules
  -- Single traversal to collect terms, positions, and binders
  let (terms, _, binderCache) := collectTermsPositionsAndBinders infoTree text
  let some term := findOutermostTerm terms text position (LeanPrism.anyRuleApplies rules ·)
    | return none
  let nav : NavigationContext := { binderCache, fileUri }

  let lctx := term.termInfo.lctx.sanitizeNames.run' {options := {}}
  let ppCtx := term.ctx.toPPContext lctx
  let (nodes, definitionType) ← term.ctx.runMetaM lctx do
    let nodes ← analyze term.termInfo.expr lctx ppCtx nav (some term.termInfo.stx)
    -- Use expectedType from TermInfo when available to avoid Meta.inferType
    let tyStr ← match term.termInfo.expectedType? with
      | some ty => ppExprStr ppCtx ty
      | none => ppExprStr ppCtx (← Meta.inferType term.termInfo.expr)
    return (nodes, some (RichText.plain tyStr))

  if nodes.isEmpty then return none

  let graphNodes ← nodes.mapM fun node => effectNodeToGraphNode nodes node ppCtx text diagnostics
  return some {
    displayStyle := .effectflow
    blockName := getBlockNameFromContext term.ctx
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
