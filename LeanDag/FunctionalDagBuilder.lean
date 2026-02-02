import Lean
import Lean.Meta.Basic
import LeanDag.Protocol
import LeanDag.NameUtils
import LeanDag.DagBuilder
import LeanDag.Logging

open Lean Elab Server Meta
open LeanDag (logToFile)

namespace LeanDag.FunctionalDagBuilder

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
  deriving Inhabited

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

/-- Unwrap mdata wrappers from an expression. -/
def unwrapMdata : Expr → Expr
  | .mdata _ inner => unwrapMdata inner
  | e => e

/-- Check if expression is an if-then-else (application of ite or dite). -/
def isIfThenElse (e : Expr) : Bool :=
  match (unwrapMdata e).getAppFn with
  | .const name _ => name == ``ite || name == ``dite
  | _ => false

/-- Extract condition and branches from ite/dite expression.
    Returns (condition, thenBranch, elseBranch) if it's an if-then-else. -/
def getIfThenElseBranches (e : Expr) : Option (Expr × Expr × Expr) :=
  let e := unwrapMdata e
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const name _ =>
    if name == ``ite then
      -- ite : {α : Sort u} → (c : Prop) → [Decidable c] → α → α → α
      -- args: [α, c, inst, thenBranch, elseBranch]
      if args.size >= 5 then
        some (args[1]!, args[3]!, args[4]!)
      else none
    else if name == ``dite then
      -- dite : {α : Sort u} → (c : Prop) → [Decidable c] → (c → α) → (¬c → α) → α
      -- args: [α, c, inst, thenFn, elseFn]
      if args.size >= 5 then
        some (args[1]!, args[3]!, args[4]!)
      else none
    else none
  | _ => none

/-- Check if expression is a match/casesOn expression. -/
def isMatchExpr (e : Expr) : Bool :=
  match (unwrapMdata e).getAppFn with
  | .const name _ =>
    -- Check the last component of the name
    match name with
    | .str _ s => s == "casesOn" || s == "recOn"
    | _ => false
  | _ => false

/-- Get the scrutinee (matched value) from a match expression. -/
def getMatchScrutinee (e : Expr) : Option Expr :=
  let e := unwrapMdata e
  let args := e.getAppArgs
  -- The scrutinee is typically the first non-motive argument
  -- Format varies by recursor, but generally: [motive, scrutinee, ...arms]
  if args.size >= 2 then some args[1]! else none

/-- Check if expression is a boolean AND (&&) or logical And. -/
def isConjunction (e : Expr) : Bool :=
  match (unwrapMdata e).getAppFn with
  | .const name _ => name == ``And || name == ``Bool.and || name == ``and
  | _ => false

/-- Extract the two sides of a conjunction.
    Returns (left, right) if it's a conjunction. -/
def getConjunctionParts (e : Expr) : Option (Expr × Expr) :=
  let e := unwrapMdata e
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const name _ =>
    if name == ``And then
      -- And : Prop → Prop → Prop
      if args.size >= 2 then some (args[0]!, args[1]!) else none
    else if name == ``Bool.and || name == ``and then
      -- Bool.and : Bool → Bool → Bool
      if args.size >= 2 then some (args[0]!, args[1]!) else none
    else none
  | _ => none

/-- Flatten nested conjunctions into a list of atomic conditions.
    E.g., (a && b && c) becomes [a, b, c]. -/
partial def flattenConjunction (e : Expr) : List Expr :=
  match getConjunctionParts e with
  | some (left, right) => flattenConjunction left ++ flattenConjunction right
  | none => [e]

/-- Check if this is a user-level term worth showing in the DAG.
    We want: let-bindings, lambda abstractions, if-then-else, match.
    We DON'T want: internal elaboration details, trivial applications,
    or simple variable binders (function params shown in "Given" pane). -/
def isSignificantTerm (termInfo : Elab.TermInfo) : Bool :=
  isSignificantExpr termInfo.expr
where
  isSignificantExpr (e : Expr) : Bool :=
    match e with
    | .letE .. => true        -- let bindings
    | .lam .. => true         -- lambda abstractions (shows the body)
    | .mdata _ inner => isSignificantExpr inner  -- unwrap mdata
    | .app .. => isIfThenElse e || isMatchExpr e
    | _ => false

/-- Get the node kind for an expression. -/
def getNodeKind (e : Expr) : NodeKind :=
  match e with
  | .letE .. => .letBinding
  | .lam .. => .lambda
  | .mdata _ inner => getNodeKind inner
  | .app .. =>
    if isIfThenElse e then .ifCondition
    else if isMatchExpr e then .matchExpr
    else .other
  | _ => .other

/-- Collect TermInfo nodes from InfoTree using foldInfo. -/
def collectTermInfos (pctx : TermParserContext) (infoTree : InfoTree)
    : RequestM (List ParsedTermStep) := do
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
      if isSignificantTerm termInfo then
        match info.pos?, info.range?, termInfo.stx.getRange? with
        | some _, _, _ => (ip + 1, ir, sr, n)
        | none, some _, _ => (ip, ir + 1, sr, n)
        | none, none, some _ => (ip, ir, sr + 1, n)
        | none, none, none => (ip, ir, sr, n + 1)
      else (ip, ir, sr, n)
    | _ => (ip, ir, sr, n)
  _ ← logToFile s!"    significant: info.pos={infoPos}, info.range={infoRange}, stx.range={stxRange}, none={none_}"

  let steps := infoTree.foldInfo (init := []) fun ctx info acc =>
    match info with
    | .ofTermInfo termInfo =>
      if isSignificantTerm termInfo then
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
      let inferredTypeStr ← ctx.runMetaM lctx do
        let ty ← Meta.inferType termInfo.expr
        pure (← ppExprWithInfos ppCtx ty).fmt.pretty

      -- Flatten condition into parts (e.g., a && b && c → [a, b, c])
      -- For Bool conditions: ite uses `@Eq Bool boolExpr true` as the Prop
      -- So we extract args[1] which is the actual Bool expression
      let condFn := (unwrapMdata cond).getAppFn
      let condFnName := match condFn with
        | .const name _ => name.toString
        | _ => "not-a-const"
      let condArgs := (unwrapMdata cond).getAppArgs
      -- Eq args: [type, left, right] -> we want left (the Bool expr)
      let boolExpr := if condFnName == "Eq" && condArgs.size >= 2 then condArgs[1]! else cond
      let boolFn := (unwrapMdata boolExpr).getAppFn
      let boolFnName := match boolFn with
        | .const name _ => name.toString
        | _ => "not-a-const"
      _ ← logToFile s!"    condition fn: {condFnName}, boolExpr fn: {boolFnName}, isConjunction(bool): {isConjunction boolExpr}"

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
        }
        condPartSteps := condPartSteps ++ [partStep]

      -- If-condition node (only if there were condition parts)
      let condStep : ParsedTermStep := {
        expression := "if ..."
        bindings := bindings
        expectedType := some inferredTypeStr
        isBinder := false
        position := ⟨lspPos.line, lspPos.character + condParts.length⟩
        depth := condParts.length
        nodeKind := .ifCondition
      }

      -- Then branch node
      let thenStep : ParsedTermStep := {
        expression := thenStr
        bindings := bindings
        expectedType := some inferredTypeStr
        isBinder := false
        position := ⟨lspPos.line + 1, lspPos.character + 2⟩
        depth := condParts.length + 1
        nodeKind := .thenBranch
        branchLabel := some "then"
      }
      -- Else branch node
      let elseStep : ParsedTermStep := {
        expression := elseStr
        bindings := bindings
        expectedType := some inferredTypeStr
        isBinder := false
        position := ⟨lspPos.line + 2, lspPos.character + 2⟩
        depth := condParts.length + 1
        nodeKind := .elseBranch
        branchLabel := some "else"
      }
      result := elseStep :: thenStep :: condStep :: (condPartSteps ++ result)
    else
      -- Regular node (let binding, lambda, etc.)
      let exprStr := (← ppExprWithInfos ppCtx termInfo.expr).fmt.pretty
      let inferredTypeStr ← ctx.runMetaM lctx do
        let ty ← Meta.inferType termInfo.expr
        pure (← ppExprWithInfos ppCtx ty).fmt.pretty

      let step : ParsedTermStep := {
        expression := exprStr
        bindings := bindings
        expectedType := some inferredTypeStr
        isBinder := termInfo.isBinder
        position := lspPos
        depth := 0
        nodeKind := nodeKind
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

/-- Build CompleteFunctionalDag from parsed steps. -/
def buildDag (steps : List ParsedTermStep) (position : Lsp.Position) (definitionName : Option String)
    : CompleteFunctionalDag :=
  if steps.isEmpty then {} else Id.run do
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

    -- Build nodes with proper branching structure
    let mut nodes : Array FunctionalDagNode := #[]
    let mut parentStack : List (Nat × List ParsedBinding) := [] -- (nodeId, bindings)
    let mut lastConditionId : Option Nat := none  -- Track last if-condition for branches
    let mut lastConditionPartId : Option Nat := none  -- Track last condition part for chaining

    for h : idx in [:dedupedSteps.size] do
      let step := dedupedSteps[idx]

      -- Determine parent based on node kind
      let mut parentId : Option Nat := none
      let mut parentBindings : List ParsedBinding := []
      let mut depth := parentStack.length

      match step.nodeKind with
      | .conditionPart =>
        -- Condition parts chain together: first uses binding scope, rest use previous part
        match lastConditionPartId with
        | some pid =>
          parentId := some pid
          if let some pnode := nodes[pid]? then
            depth := pnode.depth + 1
          parentBindings := step.bindings
        | none =>
          -- First condition part uses binding scope
          for (pid, pbindings) in parentStack do
            if pbindings.length <= step.bindings.length then
              parentId := some pid
              parentBindings := pbindings
              break
        lastConditionPartId := some idx
      | .ifCondition =>
        -- If-condition connects to last condition part (or binding scope if no parts)
        match lastConditionPartId with
        | some pid =>
          parentId := some pid
          if let some pnode := nodes[pid]? then
            depth := pnode.depth + 1
          parentBindings := step.bindings
        | none =>
          for (pid, pbindings) in parentStack do
            if pbindings.length <= step.bindings.length then
              parentId := some pid
              parentBindings := pbindings
              break
        lastConditionId := some idx
        lastConditionPartId := none  -- Reset for next if-then-else
      | .thenBranch | .elseBranch =>
        -- Branches connect to their condition node
        parentId := lastConditionId
        if let some pid := lastConditionId then
          if let some pnode := nodes[pid]? then
            depth := pnode.depth + 1
        parentBindings := step.bindings  -- Same bindings as condition
      | .matchExpr =>
        -- Match expressions use binding scope and become condition for arms
        for (pid, pbindings) in parentStack do
          if pbindings.length <= step.bindings.length then
            parentId := some pid
            parentBindings := pbindings
            break
        lastConditionId := some idx
      | _ =>
        -- Regular nodes use binding scope
        for (pid, pbindings) in parentStack do
          if pbindings.length <= step.bindings.length then
            parentId := some pid
            parentBindings := pbindings
            break

      let newBindingIndices := computeNewBindings parentBindings step.bindings

      let node : FunctionalDagNode := {
        id := idx
        expression := .plain step.expression
        bindingsBefore := (parentBindings.map (·.binding)).toArray
        bindingsAfter := (step.bindings.map (·.binding)).toArray
        newBindingIndices := newBindingIndices
        expectedType := step.expectedType.map AnnotatedTextTree.plain
        position := step.position
        children := #[] -- Will be filled in second pass
        parent := parentId
        depth := depth
      }
      nodes := nodes.push node

      -- Only push nodes that introduce new scope to parent stack
      -- Condition parts, if-conditions, branches, and match arms don't introduce new binding scope
      if step.nodeKind != .conditionPart && step.nodeKind != .ifCondition &&
         step.nodeKind != .thenBranch && step.nodeKind != .elseBranch && step.nodeKind != .matchArm then
        parentStack := (idx, step.bindings) :: parentStack

    -- Second pass: fill in children
    let mut nodesWithChildren := nodes
    for node in nodes do
      if let some pid := node.parent then
        if let some parent := nodesWithChildren[pid]? then
          nodesWithChildren := nodesWithChildren.set! pid
            { parent with children := parent.children.push node.id }

    -- Find root and current node
    let rootNodeId := if nodesWithChildren.isEmpty then none else some 0
    let nodesIndexed : List (FunctionalDagNode × Nat) := nodesWithChildren.toList.zipIdx
    let currentNodeId := nodesIndexed.findSome? fun (node, idx) =>
      if node.position.line <= position.line then some idx else none

    -- Get initial bindings: function parameters from the first node's bindingsAfter
    -- These are the bindings that exist at the start of the function body
    let initialBindings := match nodesWithChildren[0]? with
      | some firstNode =>
        -- Get function parameters (not let bindings) from the first node's context
        firstNode.bindingsAfter.filter fun b => b.bindingKind == .funParam
      | none => #[]

    -- Get definition type from first step's expected type
    let definitionType := dedupedSteps[0]?.bind (·.expectedType) |>.map AnnotatedTextTree.plain

    return {
      nodes := nodesWithChildren
      rootNodeId := rootNodeId
      currentNodeId := currentNodeId
      initialBindings := initialBindings
      definitionName := definitionName
      definitionType := definitionType
      orphans := #[]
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

/-- Parse term-mode InfoTree and build functional DAG. -/
def computeFunctionalDag (snap : Snapshots.Snapshot) (position : Lsp.Position) : RequestM (Option CompleteFunctionalDag) := do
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

  -- Get definition name from InfoTree
  let definitionName := getDefinitionName snap.infoTree

  let dag := buildDag steps position definitionName
  logToFile s!"  buildDag returned {dag.nodes.size} nodes"

  return some dag

end LeanDag.FunctionalDagBuilder
