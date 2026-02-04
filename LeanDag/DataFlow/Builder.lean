import Lean
import Lean.Meta.Basic
import LeanDag.Protocol
import LeanDag.Graph
import LeanDag.NameUtils
import LeanDag.Logging
import LeanDag.DataFlow.Types
import LeanDag.DataFlow.TermPatterns
import LeanDag.DataFlow.Traverse

open Lean Elab Server Meta
open LeanDag (logToFile getDefinitionName)
open LeanDag.Graph.DataFlowKind
open LeanDag.DataFlow (unwrapMdata)
open LeanDag.DataFlow.TermPatterns (isIfThenElse getIfThenElseBranches
  isMatchExpr getMatchScrutinee isConjunction getConjunctionParts flattenConjunction extractBoolCondition)

namespace LeanDag.DataFlow.Builder

/-! ## Parsed Term Types

These types collect term-mode information from InfoTree TermInfo nodes.
-/

/-- A parsed binding from LocalContext. -/
structure ParsedBinding where
  binding : LocalBinding
  fvarId : FVarId
  deriving Inhabited

instance : BEq ParsedBinding where beq b1 b2 := b1.fvarId == b2.fvarId

/-- Kind of node in the functional DAG. -/
inductive NodeKind
  | letBinding    -- let x := e; body
  | lambda        -- fun x => body
  | conditionPart -- part of a compound condition (e.g., left side of &&)
  | ifCondition   -- if cond then ... else ...
  | thenBranch    -- then branch of if-then-else
  | elseBranch    -- else branch of if-then-else
  | matchExpr     -- match e with ...
  | matchArm      -- | pattern => body
  | other         -- fallback
  deriving Inhabited, BEq

/-- A parsed term step from TermInfo. -/
structure ParsedTermStep where
  /-- The expression at this step. -/
  expression : String
  /-- Bindings in scope at this step. -/
  bindings : List ParsedBinding
  /-- Expected type (if available). -/
  expectedType : Option String
  /-- Whether this step introduces a new binding. -/
  isBinder : Bool
  /-- Source position. -/
  position : Lsp.Position
  /-- Depth hint from tree structure. -/
  depth : Nat
  /-- Kind of node for branching structure. -/
  nodeKind : NodeKind := .other
  /-- Label for branch nodes (e.g., "then", "else", pattern). -/
  branchLabel : Option String := none
  /-- Whether this expression is complete (no sorry, holes, or metavariables). -/
  isComplete : Bool := true
  deriving Inhabited

/-! ## Completeness Detection -/

/-- Check if an expression contains sorry (sorryAx).
    We only check for sorryAx since that's what `sorry` elaborates to.
    Internal metavariables are common in elaborated expressions and don't indicate incompleteness. -/
partial def hasSorry (e : Expr) : Bool :=
  match e with
  | .const ``sorryAx _ => true
  | .app fn arg => hasSorry fn || hasSorry arg
  | .lam _ ty body _ => hasSorry ty || hasSorry body
  | .forallE _ ty body _ => hasSorry ty || hasSorry body
  | .letE _ ty val body _ => hasSorry ty || hasSorry val || hasSorry body
  | .mdata _ inner => hasSorry inner
  | .proj _ _ struct => hasSorry struct
  | _ => false

/-- Check if an expression is complete (no sorry). -/
def isCompleteExpr (e : Expr) : Bool := !hasSorry e

/-! ## Binder Location Cache (reused from InfoTreeParser) -/

abbrev BinderCache := Std.HashMap FVarId Lsp.Position

def buildBinderCache (infoTree : InfoTree) (text : FileMap) : BinderCache :=
  infoTree.foldInfo (init := {}) fun _ctx info cache =>
    match info with
    | .ofTermInfo { isBinder := true, expr := .fvar fvarId .., .. } =>
      match info.range? with
      | some range => cache.insert fvarId (text.utf8PosToLspPos range.start)
      | none => cache
    | _ => cache

/-! ## Parsing Context -/

structure TermParserContext where
  binderCache : BinderCache
  fileUri : String
  text : FileMap

/-! ## Binding Formatting -/

/-- Determine the binding kind from LocalDecl. -/
def bindingKindFromDecl (decl : LocalDecl) : BindingKind :=
  match decl.binderInfo with
  | .default => if decl.value?.isSome then .letBind else .funParam
  | .implicit | .strictImplicit => .funParam
  | .instImplicit => .funParam

/-- Format a local declaration to LocalBinding. -/
def formatBinding (ppCtx : PPContext) (decl : LocalDecl) (binderCache : BinderCache) (fileUri : String)
    : IO ParsedBinding := do
  let typeStr := (← ppExprWithInfos ppCtx decl.type).fmt.pretty
  let valueStr ← decl.value?.mapM fun v => do pure (← ppExprWithInfos ppCtx v).fmt.pretty
  let navigationLocations : Option PreresolvedNavigationTargets := match binderCache.get? decl.fvarId with
    | some pos => some { definition := some { uri := fileUri, position := pos } }
    | none => none
  let binding : LocalBinding := {
    name := decl.userName.toString.filterName
    type := .plain typeStr
    value := valueStr.map AnnotatedTextTree.plain
    id := decl.fvarId.name.toString
    bindingKind := bindingKindFromDecl decl
    isImplicit := decl.binderInfo == .implicit || decl.binderInfo == .strictImplicit
    isInstance := decl.binderInfo == .instImplicit
    navigationLocations
  }
  return { binding, fvarId := decl.fvarId }

/-- Format all bindings from LocalContext. -/
def formatBindings (ppCtx : PPContext) (lctx : LocalContext) (binderCache : BinderCache) (fileUri : String)
    : IO (List ParsedBinding) := do
  lctx.foldrM (init := []) fun decl acc => do
    if decl.isAuxDecl || decl.isImplementationDetail then return acc
    let binding ← formatBinding ppCtx decl binderCache fileUri
    return binding :: acc

/-! ## Term Info Collection -/

/-- Convert DataFlow.NodeKind to local NodeKind. -/
def convertNodeKind : LeanDag.DataFlow.NodeKind → NodeKind
  | .binding _ => .letBinding
  | .lambda _ => .lambda
  | .branch label =>
    if label == "then" then .thenBranch
    else if label == "else" then .elseBranch
    else .matchArm
  | .condition => .ifCondition
  | .conditionPart _ => .conditionPart
  | .matchScrutinee => .matchExpr
  | .result => .other

/-- Get the node kind for an expression using pattern detection.
    Uses the pattern detection functions to determine the node kind. -/
def getNodeKind (e : Expr) : NodeKind :=
  if e.isLet then .letBinding
  else if e.isLambda then .lambda
  else if TermPatterns.isIfThenElse e then .ifCondition
  else if TermPatterns.isMatchExpr e then .matchExpr
  else .other

/-- Collect TermInfo nodes from InfoTree using foldInfo. -/
def collectTermInfos (pctx : TermParserContext) (infoTree : InfoTree)
    : RequestM (List ParsedTermStep) := do
  -- Fetch rules once for significance checks
  let rules ← LeanDag.DataFlow.getRules

  -- Debug: log unique expression constructor names
  let allCtors := infoTree.foldInfo (init := []) fun _ info acc =>
    match info with
    | .ofTermInfo termInfo => termInfo.expr.ctorName :: acc
    | _ => acc
  _ ← logToFile s!"    expr ctors (unique): {allCtors.eraseDups}"

  -- Debug: count if-then-else expressions
  let iteCount := infoTree.foldInfo (init := 0) fun _ info acc =>
    match info with
    | .ofTermInfo termInfo => if isIfThenElse termInfo.expr then acc + 1 else acc
    | _ => acc
  _ ← logToFile s!"    if-then-else count: {iteCount}"

  -- Debug: count significant terms with various position sources
  let (infoPos, infoRange, stxRange, none_) := infoTree.foldInfo (init := (0, 0, 0, 0)) fun _ info (ip, ir, sr, n) =>
    match info with
    | .ofTermInfo termInfo =>
      if LeanDag.DataFlow.anyRuleApplies rules termInfo.expr then
        match info.pos?, info.range?, termInfo.stx.getRange? with
        | some _, _, _ => (ip + 1, ir, sr, n)
        | none, some _, _ => (ip, ir + 1, sr, n)
        | none, none, some _ => (ip, ir, sr + 1, n)
        | none, none, none => (ip, ir, sr, n + 1)
      else (ip, ir, sr, n)
    | _ => (ip, ir, sr, n)
  _ ← logToFile s!"    significant: info.pos={infoPos}, info.range={infoRange}, stx.range={stxRange}, none={none_}"

  -- Collect lambda info for debugging
  let lambdaInfos := infoTree.foldInfo (init := []) fun _ info acc =>
    match info with
    | .ofTermInfo termInfo =>
      if termInfo.expr.isLambda then
        if let .lam name _ body _ := termInfo.expr then
          let nameStr := name.toString
          let isSynthetic := nameStr.isSyntheticParamName
          let bodyFn := (unwrapMdata body).getAppFn
          let bodyFnName := if let .const n _ := bodyFn then n.toString else s!"non-const:{bodyFn.ctorName}"
          let isMatch := TermPatterns.isMatchExpr (unwrapMdata body)
          let isElab := TermPatterns.isElaborationLambda termInfo.expr
          let ruleApplies := LeanDag.DataFlow.anyRuleApplies rules termInfo.expr
          (nameStr, isSynthetic, bodyFnName, isMatch, isElab, ruleApplies) :: acc
        else acc
      else acc
    | _ => acc
  for (nameStr, isSynthetic, bodyFnName, isMatch, isElab, ruleApplies) in lambdaInfos do
    _ ← logToFile s!"    lambda: name={nameStr} isSynthetic={isSynthetic} bodyFn={bodyFnName} isMatch={isMatch} isElab={isElab} ruleApplies={ruleApplies}"

  let steps := infoTree.foldInfo (init := []) fun ctx info acc =>
    match info with
    | .ofTermInfo termInfo =>
      if LeanDag.DataFlow.anyRuleApplies rules termInfo.expr then
        -- Try multiple position sources
        let pos? := info.pos? <|> (info.range?.map (·.start)) <|> (termInfo.stx.getRange?.map (·.start))
        match pos? with
        | some pos =>
          let step := (ctx, termInfo, pos)
          step :: acc
        | none => acc
      else acc
    | _ => acc

  -- Process each step with its context, expanding branches
  let mut result : List ParsedTermStep := []
  for (ctx, termInfo, pos) in steps do
    let lctx := termInfo.lctx.sanitizeNames.run' {options := {}}
    let ppCtx := ctx.toPPContext lctx
    let bindings ← formatBindings ppCtx lctx pctx.binderCache pctx.fileUri
    let lspPos := pctx.text.utf8PosToLspPos pos
    let nodeKind := getNodeKind termInfo.expr

    -- For if-then-else, create separate nodes for condition parts and branches
    if let some (cond, thenBr, elseBr) := getIfThenElseBranches termInfo.expr then
      let thenStr ← ctx.runMetaM lctx do
        pure (← ppExprWithInfos ppCtx thenBr).fmt.pretty
      let elseStr ← ctx.runMetaM lctx do
        pure (← ppExprWithInfos ppCtx elseBr).fmt.pretty
      -- Use expected type from elaboration context if available
      let typeStr ← ctx.runMetaM lctx do
        match termInfo.expectedType? with
        | some expectedTy => pure (← ppExprWithInfos ppCtx expectedTy).fmt.pretty
        | none =>
          let ty ← Meta.inferType termInfo.expr
          pure (← ppExprWithInfos ppCtx ty).fmt.pretty

      -- Flatten condition into parts (e.g., a && b && c → [a, b, c])
      -- Use extractBoolCondition to handle `@Eq Bool boolExpr true` patterns
      let boolExpr := extractBoolCondition cond
      _ ← logToFile s!"    isConjunction(bool): {isConjunction boolExpr}"

      let condParts := flattenConjunction boolExpr
      _ ← logToFile s!"    condParts.length: {condParts.length}"
      let mut condPartSteps : List ParsedTermStep := []

      -- Create nodes for each condition part
      for h : i in [:condParts.length] do
        let part := condParts[i]
        let partStr ← ctx.runMetaM lctx do
          pure (← ppExprWithInfos ppCtx part).fmt.pretty
        let partStep : ParsedTermStep := {
          expression := partStr
          bindings := bindings
          expectedType := some "Bool"
          isBinder := false
          position := ⟨lspPos.line, lspPos.character + i⟩  -- Offset by index
          depth := i
          nodeKind := .conditionPart
          branchLabel := if condParts.length > 1 then some s!"condition {i + 1}" else none
          isComplete := isCompleteExpr part
        }
        condPartSteps := condPartSteps ++ [partStep]

      -- If-condition node (only if there were condition parts)
      let condStep : ParsedTermStep := {
        expression := "if ..."
        bindings := bindings
        expectedType := some typeStr
        isBinder := false
        position := ⟨lspPos.line, lspPos.character + condParts.length⟩
        depth := condParts.length
        nodeKind := .ifCondition
        isComplete := isCompleteExpr termInfo.expr
      }

      -- Then branch node
      let thenStep : ParsedTermStep := {
        expression := thenStr
        bindings := bindings
        expectedType := some typeStr
        isBinder := false
        position := ⟨lspPos.line + 1, lspPos.character + 2⟩
        depth := condParts.length + 1
        nodeKind := .thenBranch
        branchLabel := some "then"
        isComplete := isCompleteExpr thenBr
      }
      -- Else branch node
      let elseStep : ParsedTermStep := {
        expression := elseStr
        bindings := bindings
        expectedType := some typeStr
        isBinder := false
        position := ⟨lspPos.line + 2, lspPos.character + 2⟩
        depth := condParts.length + 1
        nodeKind := .elseBranch
        branchLabel := some "else"
        isComplete := isCompleteExpr elseBr
      }
      result := elseStep :: thenStep :: condStep :: (condPartSteps ++ result)
    else
      -- Regular node (let binding, lambda, etc.)
      let exprStr := (← ppExprWithInfos ppCtx termInfo.expr).fmt.pretty
      -- For lambdas, show the body's return type (the "goal"), not the function type
      -- For other expressions, use expected type or inferred type
      let typeStr ← ctx.runMetaM lctx do
        let ty ← Meta.inferType termInfo.expr
        -- If this is a function type (from a lambda), extract the codomain (return type)
        let goalTy := match ty with
          | .forallE _ _ body _ => body  -- Get the return type
          | _ => ty
        pure (← ppExprWithInfos ppCtx goalTy).fmt.pretty

      let step : ParsedTermStep := {
        expression := exprStr
        bindings := bindings
        expectedType := some typeStr
        isBinder := termInfo.isBinder
        position := lspPos
        depth := 0
        nodeKind := nodeKind
        isComplete := isCompleteExpr termInfo.expr
      }
      result := step :: result

  return result

/-! ## DAG Building -/

/-- Compute which bindings are new compared to parent. -/
def computeNewBindings (parentBindings childBindings : List ParsedBinding) : Array Nat :=
  let withIndices : List (ParsedBinding × Nat) := childBindings.zipIdx
  (withIndices.filterMap fun (binding, idx) =>
    if parentBindings.any fun p => p.fvarId == binding.fvarId then none
    else some idx).toArray

/-- Convert NodeKind to graph kind string. -/
def nodeKindToString : NodeKind → String
  | .letBinding => binding
  | .lambda => lambda
  | .conditionPart => conditionPart
  | .ifCondition => condition
  | .thenBranch => branch
  | .elseBranch => branch
  | .matchExpr => matchScrutinee
  | .matchArm => branch
  | .other => result

/-- Convert bindings to JSON for metadata. -/
def bindingsToJson (bindings : Array LocalBinding) : Json :=
  .arr (bindings.map fun b => Json.mkObj [
    ("name", b.name),
    ("id", b.id),
    ("type", b.type.toPlainText),
    ("binding_kind", match b.bindingKind with
      | .letBind => "let_bind"
      | .funParam => "fun_param"
      | .matchVar => "match_var"
      | .forVar => "for_var")
  ])

/-- Intermediate node during DAG construction. -/
structure IntermediateNode where
  nodeKind : NodeKind
  expression : String
  bindings : List ParsedBinding
  parentBindings : List ParsedBinding
  expectedType : Option String
  position : Lsp.Position
  depth : Nat
  parentId : Option Nat
  isComplete : Bool
  branchLabel : Option String
  deriving Inhabited

/-- Build GenericDag from parsed steps. -/
def buildDag (steps : List ParsedTermStep) (position : Lsp.Position) (definitionName : Option String)
    : GenericDag :=
  if steps.isEmpty then { displayStyle := .dataflow, nodes := #[], metadata := Json.mkObj [] } else Id.run do
    -- Sort by position (line, then character)
    let sortedSteps := steps.toArray.insertionSort fun a b =>
      a.position.line < b.position.line ||
      (a.position.line == b.position.line && a.position.character < b.position.character)

    -- Deduplicate: keep only one step per (position, expression) pair
    let mut seen : Std.HashSet (Nat × Nat × String) := {}
    let mut dedupedSteps : Array ParsedTermStep := #[]
    for step in sortedSteps do
      let key := (step.position.line, step.position.character, step.expression)
      if !seen.contains key then
        seen := seen.insert key
        dedupedSteps := dedupedSteps.push step

    -- Build intermediate nodes to collect parent/children relationships
    let mut intermediateNodes : Array IntermediateNode := #[]
    let mut parentStack : List (Nat × List ParsedBinding) := []
    let mut lastConditionId : Option Nat := none
    let mut lastConditionPartId : Option Nat := none

    for h : idx in [:dedupedSteps.size] do
      let step := dedupedSteps[idx]

      -- Determine parent based on node kind
      let mut parentId : Option Nat := none
      let mut parentBindings : List ParsedBinding := []
      let mut depth := parentStack.length

      match step.nodeKind with
      | .conditionPart =>
        match lastConditionPartId with
        | some pid =>
          parentId := some pid
          if let some node := intermediateNodes[pid]? then
            depth := node.depth + 1
          parentBindings := step.bindings
        | none =>
          for (pid, pbindings) in parentStack do
            if pbindings.length <= step.bindings.length then
              parentId := some pid
              parentBindings := pbindings
              break
        lastConditionPartId := some idx
      | .ifCondition =>
        match lastConditionPartId with
        | some pid =>
          parentId := some pid
          if let some node := intermediateNodes[pid]? then
            depth := node.depth + 1
          parentBindings := step.bindings
        | none =>
          for (pid, pbindings) in parentStack do
            if pbindings.length <= step.bindings.length then
              parentId := some pid
              parentBindings := pbindings
              break
        lastConditionId := some idx
        lastConditionPartId := none
      | .thenBranch | .elseBranch =>
        parentId := lastConditionId
        if let some pid := lastConditionId then
          if let some node := intermediateNodes[pid]? then
            depth := node.depth + 1
        parentBindings := step.bindings
      | .matchExpr =>
        for (pid, pbindings) in parentStack do
          if pbindings.length <= step.bindings.length then
            parentId := some pid
            parentBindings := pbindings
            break
        lastConditionId := some idx
      | _ =>
        for (pid, pbindings) in parentStack do
          if pbindings.length <= step.bindings.length then
            parentId := some pid
            parentBindings := pbindings
            break

      intermediateNodes := intermediateNodes.push {
        nodeKind := step.nodeKind
        expression := step.expression
        bindings := step.bindings
        parentBindings := parentBindings
        expectedType := step.expectedType
        position := step.position
        depth := depth
        parentId := parentId
        isComplete := step.isComplete
        branchLabel := step.branchLabel
      }

      if step.nodeKind != .conditionPart && step.nodeKind != .ifCondition &&
         step.nodeKind != .thenBranch && step.nodeKind != .elseBranch && step.nodeKind != .matchArm then
        parentStack := (idx, step.bindings) :: parentStack

    -- Second pass: collect children for each node
    let mut childrenMap : Std.HashMap Nat (Array Nat) := {}
    for h : idx in [:intermediateNodes.size] do
      if let some node := intermediateNodes[idx]? then
        if let some pid := node.parentId then
          let children := childrenMap.get? pid |>.getD #[]
          childrenMap := childrenMap.insert pid (children.push idx)

    -- Build GraphNodes
    let mut nodes : Array GraphNode := #[]
    for h : idx in [:intermediateNodes.size] do
      let node := intermediateNodes[idx]!
      let children := childrenMap.get? idx |>.getD #[]
      let newBindingIndices := computeNewBindings node.parentBindings node.bindings

      -- Build metadata with bindings info
      let metadata := Json.mkObj [
        ("bindings_before", bindingsToJson (node.parentBindings.map (·.binding)).toArray),
        ("bindings_after", bindingsToJson (node.bindings.map (·.binding)).toArray),
        ("new_binding_indices", Json.arr (newBindingIndices.map fun i => toJson i)),
        ("expected_type", node.expectedType.getD ""),
        ("is_complete", node.isComplete),
        ("branch_label", node.branchLabel.getD "")
      ]

      -- Build edges from children
      let edges := children.map fun childId =>
        let childLabel := intermediateNodes[childId]?.bind (·.branchLabel)
        { target := childId, label := childLabel, kind := none, attributes := Json.mkObj [] : GraphEdge }

      let graphNode : GraphNode := {
        id := idx
        content := .plain node.expression
        kind := nodeKindToString node.nodeKind
        position := node.position
        edges := edges
        parent := node.parentId
        depth := node.depth
        metadata := metadata
      }
      nodes := nodes.push graphNode

    -- Find root and current node
    let rootNodeId := if nodes.isEmpty then none else some 0
    let nodesIndexed : List (GraphNode × Nat) := nodes.toList.zipIdx
    let currentNodeId := nodesIndexed.findSome? fun (gn, idx) =>
      if gn.position.line <= position.line then some idx else none

    -- Get initial bindings: function parameters from all nodes (they share the outer context)
    -- Use the union of funParam bindings across all nodes to ensure we capture outer parameters
    let allFunParams := intermediateNodes.foldl (init := #[]) fun acc node =>
      let nodeParams := (node.bindings.map (·.binding)).toArray.filter fun b =>
        b.bindingKind == .funParam
      -- Add new params (by id) that aren't already in acc
      nodeParams.foldl (init := acc) fun acc' param =>
        if acc'.any fun p => p.id == param.id then acc' else acc'.push param
    let initialContext := allFunParams

    -- Get definition type from first step's expected type
    let definitionType := dedupedSteps[0]?.bind (·.expectedType) |>.map AnnotatedTextTree.plain

    return {
      displayStyle := .dataflow
      nodes := nodes
      rootNodeId := rootNodeId
      currentNodeId := currentNodeId
      initialContext := initialContext
      definitionName := definitionName
      definitionType := definitionType
      orphans := #[]
      metadata := Json.mkObj []
    }

/-! ## Main Entry Point -/

/-- Check if a tactic is from a `by` proof block (not internal `do` elaboration). -/
def isByProofTactic (tacticInfo : Elab.TacticInfo) : Bool :=
  -- Check the syntax to see if it's a real proof tactic
  match tacticInfo.stx with
  | .node _ kind _ =>
    let kindStr := kind.toString
    -- Proof tactics live in Lean.Parser.Tactic namespace
    -- `do` notation uses Lean.Parser.Term.do* and similar
    kindStr.startsWith "Lean.Parser.Tactic" ||
    -- Also check for common tactic commands
    kindStr == "Lean.Parser.Command.declaration"
  | .atom _ val =>
    -- Atom-based tactics like `trivial`, `assumption`, etc.
    val == "trivial" || val == "assumption" || val == "rfl" || val == "decide"
  | _ => false

/-- Check if InfoTree contains term-mode code (not a `by` proof block). -/
def isTermModeTree (infoTree : InfoTree) : Bool :=
  -- A tree is term-mode if it has TermInfo but no real `by` proof tactics
  -- (`do` notation generates TacticInfo internally, but those aren't user proof tactics)
  let hasByProofTactic := infoTree.foldInfo (init := false) fun _ info acc =>
    match info with
    | .ofTacticInfo tacticInfo => acc || isByProofTactic tacticInfo
    | _ => acc
  let hasTermInfo := infoTree.foldInfo (init := false) fun _ info acc =>
    acc || info matches .ofTermInfo _
  hasTermInfo && !hasByProofTactic

/-- Parse term-mode InfoTree and build GenericDag with dataflow display style. -/
def computeFunctionalDag (snap : Snapshots.Snapshot) (position : Lsp.Position) : RequestM (Option GenericDag) := do
  let doc ← RequestM.readDoc
  let text := doc.meta.text

  logToFile s!"computeFunctionalDag: position={position}"

  -- Check if this is term-mode
  let isTermMode := isTermModeTree snap.infoTree
  logToFile s!"  isTermModeTree={isTermMode}"
  unless isTermMode do return none

  let pctx : TermParserContext := {
    binderCache := buildBinderCache snap.infoTree text
    fileUri := doc.meta.uri
    text := text
  }

  let steps ← collectTermInfos pctx snap.infoTree
  logToFile s!"  collectTermInfos returned {steps.length} steps"
  if steps.isEmpty then
    logToFile s!"  returning none (no steps)"
    return none

  -- Debug: log all bindings from collected steps
  for step in steps do
    let bindingInfo := step.bindings.map fun b =>
      let kindStr := match b.binding.bindingKind with
        | .funParam => "funParam"
        | .letBind => "letBind"
        | .matchVar => "matchVar"
        | .forVar => "forVar"
      s!"{b.binding.name}:{kindStr}"
    logToFile s!"    step bindings: {bindingInfo}"

  -- Get definition name from InfoTree
  let definitionName := getDefinitionName snap.infoTree

  let dag := buildDag steps position definitionName
  logToFile s!"  buildDag returned {dag.nodes.size} nodes"
  logToFile s!"  initialContext size: {dag.initialContext.size}"
  for b in dag.initialContext do
    let kindStr := match b.bindingKind with
      | .funParam => "funParam"
      | .letBind => "letBind"
      | .matchVar => "matchVar"
      | .forVar => "forVar"
    logToFile s!"    initialContext: {b.name} : {b.type.toPlainText} ({kindStr})"

  return some dag

end LeanDag.DataFlow.Builder
