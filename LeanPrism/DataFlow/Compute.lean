import Lean
import Lean.Meta.Basic
import LeanPrism.Protocol
import LeanPrism.Graph
import LeanPrism.SearchExpression
import LeanPrism.Logging
import LeanPrism.DataFlow.Types
import LeanPrism.SemanticTableau.Builder

open Lean Elab Server Meta
open LeanPrism (getBlockName getBlockKind)
open LeanPrism.SearchExpression (CollectedTerm DagContext BinderCache buildBinderCache collectTermsAndPositions findOutermostTerm findCurrentNodeId ppExprStr)
open LeanPrism.DataFlow
open LeanPrism.SemanticTableau (DiagnosticsArray extractDiagnosticsForRange)
open LeanPrism.SemanticTableau.InfoTreeParser (SourceRange)

namespace LeanPrism.DataFlow

private def maxTraverseDepth : Nat := 20

def extendContext (lctx : LocalContext) (binders : Array EnclosingBinder)
    : MetaM (LocalContext × Array Expr) :=
  binders.foldlM (init := (lctx, #[])) fun (ctx, fvs) binder => do
    let fvarId ← mkFreshFVarId
    return (ctx.mkLocalDecl fvarId binder.name binder.type, fvs.push (.fvar fvarId))

structure TraversedNode where
  node : RuleNode
  depth : Nat
  parentIdx : Option Nat
  binders : Array EnclosingBinder
  lctx : LocalContext  -- per-node local context

abbrev TraversalResult := List TraversedNode

private def toAbsoluteParent (node : RuleNode) (baseOffset : Nat) (inheritedParent : Option Nat) : Option Nat :=
  node.parentIndex.map (· + baseOffset) |>.orElse fun _ => inheritedParent

partial def traverseExpr (lctx : LocalContext) (e : Expr) (depth : Nat) (baseOffset : Nat)
    (inheritedParent : Option Nat := none) (binders : Array EnclosingBinder := #[])
    : MetaM TraversalResult := do
  if depth >= maxTraverseDepth then return []
  let some rule ← registry.findRule e | return []
  let some result ← rule.run e lctx | return []

  -- Extend local context with accumulated binders for this node
  let (extLctx, _) ← extendContext lctx binders
  let nodes := result.nodes.toList.map fun node =>
    { node, depth, parentIdx := toAbsoluteParent node baseOffset inheritedParent, binders, lctx := extLctx }

  let newOffset := baseOffset + result.nodes.size
  let some children := result.children | return nodes

  let (childNodes, _) ← children.toList.foldlM (init := ([], newOffset))
    fun (acc, offset) (child, parentIdx, childBinders) => do
      let childResult ← traverseExpr lctx child (depth + 1) offset
        (some (parentIdx + baseOffset)) (binders ++ childBinders)
      return (acc ++ childResult, offset + childResult.length)

  return nodes ++ childNodes

structure PrettyPrintedNode where
  kind : NodeKind
  content : String
  position : Option Nat  -- byte offset, assigned later
  endPosition : Option Nat  -- end byte offset
  parentIdx : Option Nat
  edgeStrength : Nat
  expectedType : String
  isComplete : Bool
  bindings : List ParsedBinding  -- per-node bindings
  displayExpr : Expr  -- for position matching
  deriving Inhabited

/-- Get the head constant name of an expression (for position matching). -/
def getHeadConstName (e : Expr) : Option Name :=
  match e.getAppFn with
  | .const n _ => some n
  | _ => none

def ppTraversedNode (term : CollectedTerm) (baseLctx : LocalContext) (t : TraversedNode)
    (nav : SearchExpression.NavigationContext) : IO PrettyPrintedNode := do
  let (content, expectedType, nodeBindings) ← term.ctx.runMetaM baseLctx do
    let (extLctx, fvars) ← extendContext baseLctx t.binders
    let substExpr := if t.binders.isEmpty then t.node.expr else t.node.expr.instantiate fvars.reverse
    -- For branch nodes (match arms), use lambdaTelescope to properly instantiate bound variables
    let (exprToPrint, printLctx) ← match t.node.kind with
      | .branch _ => lambdaTelescope substExpr fun _ body => return (body, ← getLCtx)
      | _ => pure (substExpr, extLctx)
    let content ← ppExprStr (term.ctx.toPPContext printLctx) exprToPrint
    let expectedType ← match term.termInfo.expectedType? with
      | some ty => forallBoundedTelescope ty (some 1) fun _ body => do
          ppExprStr (term.ctx.toPPContext (← getLCtx)) body
      | none => forallBoundedTelescope (← Meta.inferType substExpr) (some 1) fun _ body => do
          ppExprStr (term.ctx.toPPContext (← getLCtx)) body
    -- Format bindings for this node's local context
    let bindings ← formatBindings (term.ctx.toPPContext extLctx) extLctx nav
    return (content, expectedType, bindings)

  return { kind := t.node.kind, content, position := none, endPosition := none, parentIdx := t.parentIdx,
           edgeStrength := t.node.edgeStrength, expectedType, isComplete := isCompleteExpr t.node.expr,
           bindings := nodeBindings, displayExpr := t.node.expr }

def buildChildrenMap (nodes : Array PrettyPrintedNode) : Std.HashMap Nat (Array (Nat × Nat)) :=
  nodes.zipIdx.foldl (init := {}) fun map (node, idx) =>
    match node.parentIdx with
    | some pid => map.insert pid ((map.get? pid |>.getD #[]).push (idx, node.edgeStrength))
    | none => map

/-- Find ancestor position for nodes without direct position info. -/
private partial def findAncestorPosition (nodes : Array PrettyPrintedNode) (nodeIdx : Nat) (fuel : Nat := 100)
    : Option Nat :=
  if fuel == 0 then none
  else if h : nodeIdx < nodes.size then
    let node := nodes[nodeIdx]
    node.position <|> (node.parentIdx.bind fun pid => findAncestorPosition nodes pid (fuel - 1))
  else none

/-- Assign source positions to nodes by matching expression names to collected positions.
    Similar to EffectFlow's assignPositions. -/
def assignPositions (nodes : Array PrettyPrintedNode) (allPositions : Array (Expr × Nat × Option Nat))
    (diagnostics : DiagnosticsArray) (text : FileMap) : Array PrettyPrintedNode :=
  if nodes.isEmpty then nodes
  else
    let childrenMap := buildChildrenMap nodes
    match nodes.findIdx? (·.parentIdx.isNone) with
    | none => nodes
    | some rootIdx =>

    Id.run do
      let mut result := nodes
      let mut claimed : Std.HashSet Nat := {}
      let mut occurrences : Std.HashMap Name Nat := {}
      let mut queue : Array Nat := #[rootIdx]
      let mut visited : Std.HashSet Nat := {}

      -- First pass: assign positions by matching expression names
      while !queue.isEmpty do
        let nodeIdx := queue[0]!
        queue := queue.eraseIdx! 0
        if visited.contains nodeIdx then continue
        visited := visited.insert nodeIdx

        if nodeIdx < result.size then
          let node := result[nodeIdx]!
          if let some name := getHeadConstName node.displayExpr then
            let occIdx := occurrences.get? name |>.getD 0
            occurrences := occurrences.insert name (occIdx + 1)
            let matching := allPositions.filter fun (e, off, _) =>
              getHeadConstName e == some name && !claimed.contains off
            if let some (_, offset, endOffset) := matching[occIdx]? then
              result := result.set! nodeIdx { node with position := some offset, endPosition := endOffset }
              claimed := claimed.insert offset
          for (idx, _) in childrenMap.get? nodeIdx |>.getD #[] do
            queue := queue.push idx

      -- Second pass: for incomplete leaf nodes without positions, use error diagnostic positions
      let isLeaf := fun idx => (childrenMap.get? idx |>.getD #[]).isEmpty
      result := result.mapIdx fun idx node =>
        if node.position.isSome then node
        else if !node.isComplete && isLeaf idx then
          -- Find error diagnostic and use its position
          match diagnostics.find? fun (_, info) => info.severity == .error with
          | some (diagRange, _) => { node with
              position := some (text.lspPosToUtf8Pos diagRange.start).byteIdx,
              endPosition := some (text.lspPosToUtf8Pos diagRange.end).byteIdx }
          | none => { node with position := findAncestorPosition result idx }
        else { node with position := findAncestorPosition result idx }

      return result

def toGraphNode (nodes : Array PrettyPrintedNode) (childrenMap : Std.HashMap Nat (Array (Nat × Nat)))
    (diagnostics : DiagnosticsArray) (text : FileMap) (idx : Nat) (node : PrettyPrintedNode) : GraphNode :=
  -- Get parent's bindings for comparison
  let parentBindings : List ParsedBinding := node.parentIdx.bind (fun pid => nodes[pid]?) |>.map (·.bindings) |>.getD []
  let edges := (childrenMap.get? idx |>.getD #[]).map fun (cid, strength) =>
    { target := cid, label := nodes[cid]?.map (·.kind.branchLabel) |>.join,
      kind := none, strength := some strength, attributes := Json.mkObj [] : GraphEdge }
  -- Convert byte offset to LSP position
  let lspPos := node.position.map (fun off => text.utf8PosToLspPos ⟨off⟩) |>.getD ⟨0, 0⟩
  -- Extract diagnostics for this node's source range
  let nodeRange : SourceRange := match node.position, node.endPosition with
    | some start, some stop => { start := text.utf8PosToLspPos ⟨start⟩, stop := text.utf8PosToLspPos ⟨stop⟩ }
    | some start, none => let pos := text.utf8PosToLspPos ⟨start⟩; { start := pos, stop := pos }
    | _, _ => { start := lspPos, stop := lspPos }
  let nodeDiagnostics := extractDiagnosticsForRange diagnostics nodeRange
  { id := idx, content := .plain node.content, kind := s!"{node.kind}", position := lspPos,
    edges, parent := node.parentIdx, depth := node.parentIdx.map (· + 1) |>.getD 0,
    metadata := Json.mkObj [
      ("bindings_before", bindingsToJson (parentBindings.map (·.binding)).toArray),
      ("bindings_after", bindingsToJson (node.bindings.map (·.binding)).toArray),
      ("new_binding_indices", Json.arr (newBindingIndices parentBindings node.bindings |>.map toJson)),
      ("expected_type", node.expectedType), ("is_complete", node.isComplete),
      ("branch_label", node.kind.branchLabel.getD "") ],
    diagnostics := nodeDiagnostics }

def extractInitialContext (bindings : List ParsedBinding) : Array LocalBinding :=
  (bindings.filterMap fun b =>
    if b.binding.bindingKind == .funParam && !b.binding.name.any (· == '✝') && b.binding.name.isUserVisible
    then some b.binding else none).toArray

def computeFunctionalDagPure (infoTree : InfoTree) (position : Lsp.Position)
    (ctx : DagContext) (diagnostics : DiagnosticsArray := #[]) : IO (Option GenericDag) := do
  unless isTermModeTree infoTree do return none

  -- Collect terms with positions (like EffectFlow)
  let (terms, allPositions) := collectTermsAndPositions infoTree
  let binderCache := buildBinderCache infoTree ctx.fileMap
  let rules ← registry.getRules
  let some term := findOutermostTerm terms ctx.fileMap position (LeanPrism.anyRuleApplies rules ·)
    | return none

  let lctx := term.termInfo.lctx.sanitizeNames.run' {options := {}}
  let nav : SearchExpression.NavigationContext := { binderCache, fileUri := ctx.fileUri }

  let traversalResult ← term.ctx.runMetaM lctx (traverseExpr lctx term.termInfo.expr 0 0)
  if traversalResult.isEmpty then return none

  -- Pretty-print nodes (without positions yet)
  let ppNodes ← traversalResult.toArray.mapM (ppTraversedNode term lctx · nav)
  -- Assign positions by matching expressions to source positions
  let ppNodesWithPos := assignPositions ppNodes allPositions diagnostics ctx.fileMap
  let childrenMap := buildChildrenMap ppNodesWithPos
  let graphNodes := ppNodesWithPos.mapIdx (toGraphNode ppNodesWithPos childrenMap diagnostics ctx.fileMap)

  -- Extract initial bindings from root node
  let initialBindings := ppNodesWithPos[0]?.map (·.bindings) |>.getD []

  return some {
    displayStyle := .dataflow, nodes := graphNodes, metadata := Json.mkObj [],
    rootNodeId := if graphNodes.isEmpty then none else some 0,
    currentNodeId := findCurrentNodeId graphNodes position,
    blockInput := extractInitialContext initialBindings,
    blockName := getBlockName infoTree,
    blockKind := getBlockKind infoTree,
    blockOutput := ppNodesWithPos[0]?.map (·.expectedType) |>.map .plain,
    orphans := #[]
  }

end LeanPrism.DataFlow
