import Lean
import Lean.Meta.Basic
import Lean.Meta.CollectMVars
import LeanPrism.Protocol
import LeanPrism.SearchExpression
import LeanPrism.SemanticTableau.DiffComputation
import LeanPrism.NameUtils

open Lean Elab Server Lean.Elab
open LeanPrism.SearchExpression (BinderCache NavigationContext buildBinderCache ppExprStr)

namespace LeanPrism.SemanticTableau.InfoTreeParser

def getTacticSubstring (tInfo : Elab.TacticInfo) : Option Substring.Raw :=
  tInfo.stx.getSubstring?.join

partial def goalsAt? (t : InfoTree) (text : FileMap) (hoverPos : String.Pos.Raw) : List GoalsAtResult :=
  let gs := t.collectNodesBottomUp fun ctx i cs gs => Id.run do
    let .ofTacticInfo ti := i | return gs
    let some pos := i.pos? | return gs
    let some tailPos := i.tailPos? | return gs
    let trailSize := i.stx.getTrailingSize
    let atEOF := tailPos.byteIdx + trailSize == text.source.rawEndPos.byteIdx
    unless pos ≤ hoverPos ∧ (hoverPos.byteIdx < tailPos.byteIdx + max 1 trailSize || atEOF) do return gs
    let isClosingBracket := ti.stx.getAtomVal == "]"
    unless (gs.isEmpty || (hoverPos ≥ tailPos && gs.all (·.indented))) && !isClosingBracket do return gs
    return [{
      ctxInfo := ctx
      tacticInfo := ti
      useAfter := hoverPos > pos && !cs.any (hasNestedTactic pos tailPos)
      indented := (text.toPosition pos).column > (text.toPosition hoverPos).column && !isEmptyBy ti.stx
      priority := if hoverPos.byteIdx == tailPos.byteIdx + trailSize then 0 else 1
    }]
  let maxPrio? := gs.map (·.priority) |>.max?
  gs.filter (some ·.priority == maxPrio?)
where
  hasNestedTactic (pos tailPos) : InfoTree → Bool
    | .node i@(.ofTacticInfo _) cs => Id.run do
      if let `(by $_) := i.stx then return false
      let some pos' := i.pos? | return cs.any (hasNestedTactic pos tailPos)
      let some tailPos' := i.tailPos? | return cs.any (hasNestedTactic pos tailPos)
      if tailPos' > hoverPos && (pos', tailPos') != (pos, tailPos) then return true
      cs.any (hasNestedTactic pos tailPos)
    | .node (.ofMacroExpansionInfo _) cs => cs.any (hasNestedTactic pos tailPos)
    | _ => false
  isEmptyBy (stx : Syntax) : Bool :=
    stx.getNumArgs == 2 && stx[0].isToken "by" && stx[1].getNumArgs == 1 && stx[1][0].isMissing

structure ParsedGoal where
  obligation : LeanPrism.ProofObligation
  hypotheses : List LeanPrism.ProofContextHypothesis
  mvarId : MVarId
  deriving Inhabited

instance : BEq ParsedGoal where beq g1 g2 := g1.mvarId == g2.mvarId
instance : Hashable ParsedGoal where hash g := hash g.mvarId

structure SourceRange where
  start : Lsp.Position
  stop  : Lsp.Position
  deriving Inhabited, ToJson, FromJson

structure ParsedStep where
  tacticString            : String
  goalBefore              : ParsedGoal
  goalsAfter              : List ParsedGoal
  hypothesisDependencies  : List String
  spawnedGoals            : List ParsedGoal
  position                : SourceRange
  deriving Inhabited

structure ParseResult where
  steps    : List ParsedStep
  allGoals : Std.HashSet ParsedGoal

structure GoalChange where
  hypothesisDependencies : List String
  goalBefore             : ParsedGoal
  goalsAfter             : List ParsedGoal
  deriving Inhabited

def findUsedHypotheses (goalId : MVarId) (goalDecl : MetavarDecl) (mctxAfter : MetavarContext) : MetaM (List String) := do
  let some expr := mctxAfter.eAssignment.find? goalId | return []
  let fullExpr ← instantiateExprMVars expr
  let fvarIds := (collectFVars {} fullExpr).fvarIds
  let names := (fvarIds.filterMap goalDecl.lctx.find?).map (·.userName.toString.filterName)
  return names.filter (!·.isEmpty) |>.toList

def findAssignedMVars (goalId : MVarId) (mctxAfter : MetavarContext) : MetaM (List MVarId) := do
  let some expr := mctxAfter.eAssignment.find? goalId | return []
  let (_, s) ← (Meta.collectMVars expr).run {}
  return s.result.toList

structure ParserContext where
  infoTree    : InfoTree
  binderCache : BinderCache
  fileUri     : String
  text        : FileMap

def ParserContext.toNavigationContext (pctx : ParserContext) : NavigationContext :=
  { binderCache := pctx.binderCache, fileUri := pctx.fileUri }

def formatHypothesis (ppCtx : PPContext) (hypDecl : LocalDecl) (nav : NavigationContext)
    : IO LeanPrism.ProofContextHypothesis := do
  let typeStr ← ppExprStr ppCtx hypDecl.type
  let valueStr ← hypDecl.value?.mapM fun v => ppExprStr ppCtx v
  let navigationLocations : Option LeanPrism.PreresolvedNavigationTargets := match nav.binderCache.get? hypDecl.fvarId with
    | some pos => some { definition := some { uri := nav.fileUri, position := pos } }
    | none => none
  return {
    name := hypDecl.userName.toString.filterName
    type := LeanPrism.RichText.plain typeStr
    value := valueStr.map LeanPrism.RichText.plain
    id := hypDecl.fvarId.name.toString
    isProofTerm := hypDecl.type.isProp
    isTypeclassInstance := false
    navigationLocations
  }

def formatGoal (ctx : ContextInfo) (id : MVarId) (nav : NavigationContext)
    : IO (Option ParsedGoal) := do
  let some decl := ctx.mctx.findDecl? id | return none
  let lctx := decl.lctx.sanitizeNames.run' {options := {}}
  let ppCtx := ctx.toPPContext lctx
  let hyps ← lctx.foldrM (init := []) fun hypDecl acc => do
    if hypDecl.isAuxDecl || hypDecl.isImplementationDetail then return acc
    let hyp ← formatHypothesis ppCtx hypDecl nav
    return hyp :: acc
  let typeStr ← ppExprStr ppCtx decl.type
  let username? := match decl.userName with
    | .anonymous => none
    | name => some (toString name.eraseMacroScopes)
  let obligation : LeanPrism.ProofObligation := {
    type := LeanPrism.RichText.plain typeStr
    username := username?
    id := id.name.toString
    navigationLocations := none
    hypotheses := hyps.toArray
  }
  return some { obligation, hypotheses := hyps, mvarId := id }

def filterUnassignedGoals (goals : List MVarId) (mctx : MetavarContext) : List MVarId :=
  goals.filter fun id =>
    (mctx.findDecl? id).isSome && !mctx.eAssignment.contains id && !mctx.dAssignment.contains id

def computeGoalChanges (pctx : ParserContext) (ctx : ContextInfo) (tInfo : Elab.TacticInfo)
    : IO (List GoalChange) := do
  let goalMVars := tInfo.goalsBefore ++ tInfo.goalsAfter
  let ppCtx := { ctx with mctx := tInfo.mctxAfter }
  let goalsBefore := filterUnassignedGoals goalMVars tInfo.mctxBefore
  let goalsAfter := filterUnassignedGoals goalMVars tInfo.mctxAfter
  let commonGoals := goalsBefore.filter goalsAfter.contains
  let uniqueBefore := goalsBefore.filter (!commonGoals.contains ·)
  let uniqueAfter := goalsAfter.filter (!commonGoals.contains ·)
  uniqueBefore.filterMapM fun goalBefore => do
    let some goalDecl := tInfo.mctxBefore.findDecl? goalBefore | return none
    let (assignedMVars, hypothesisDependencies) ← ctx.runMetaM goalDecl.lctx do
      let assignedMVars ← findAssignedMVars goalBefore tInfo.mctxAfter
      let hypothesisDependencies ← findUsedHypotheses goalBefore goalDecl tInfo.mctxAfter
      return (assignedMVars, hypothesisDependencies)
    let nav := pctx.toNavigationContext
    let some goalBefore ← formatGoal ppCtx goalBefore nav | return none
    let goalsAfter ← (uniqueAfter.filter assignedMVars.contains).filterMapM fun id =>
      formatGoal ppCtx id nav
    return some { hypothesisDependencies, goalBefore, goalsAfter }

def formatRewriteSteps (stx : Syntax) (steps : List ParsedStep) : List ParsedStep :=
  match stx with
  | `(tactic| rw [$args,*] $(_)?)
  | `(tactic| rewrite [$args,*] $(_)?) =>
    let rules := args.getElems.toList
    steps.zipWith (fun step rule =>
      let ruleStr := rule.raw.getSubstring?.map (·.toString.trimAscii.toString) |>.getD step.tacticString
      { step with tacticString := s!"rw [{ruleStr}]" }) rules
  | _ => steps

def compareNameNum : Name → Name → Bool
  | .num _ n₁, .num _ n₂ => n₁ < n₂
  | .num _ _, _ => true
  | _, _ => false

def getSourceRange (sub : Substring.Raw) (text : FileMap) : SourceRange :=
  { start := text.utf8PosToLspPos sub.startPos, stop := text.utf8PosToLspPos sub.stopPos }

partial def parseTacticInfo (pctx : ParserContext) (ctx : ContextInfo) (info : Info) (acc : ParseResult)
    : IO ParseResult := do
  let some ctx := info.updateContext? ctx | panic! "unexpected context node"
  let .ofTacticInfo tInfo := info | return acc
  let some sub := getTacticSubstring tInfo | return acc
  let tacticString := (sub.toString.splitOn "\n").headD "" |>.trimAscii.toString
  let steps := formatRewriteSteps tInfo.stx acc.steps
  let position := getSourceRange sub pctx.text
  let changes ← computeGoalChanges pctx ctx tInfo

  -- If no goal changes but tactic exists, create a "no-op" step to track the tactic
  -- This ensures failed tactics like `simp_all` that make no progress get nodes
  if changes.isEmpty then
    let nav := pctx.toNavigationContext
    match tInfo.goalsBefore.head? with
    | some goalId =>
      let some goalBefore ← formatGoal ctx goalId nav | return acc
      -- Check if this goal was already processed by a child step
      if acc.allGoals.contains goalBefore then return acc
      let noOpStep : ParsedStep := {
        tacticString
        goalBefore
        goalsAfter := [goalBefore]  -- Goal unchanged
        hypothesisDependencies := []
        spawnedGoals := []
        position
      }
      return { steps := [noOpStep] ++ acc.steps, allGoals := acc.allGoals.insert goalBefore }
    | none => return acc

  let currentGoals := changes.flatMap fun c => c.goalBefore :: c.goalsAfter
  let allGoals := acc.allGoals.insertMany currentGoals
  let stepGoals := steps.flatMap fun s => s.goalsAfter ++ s.spawnedGoals
  let orphanedGoals := currentGoals.foldl Std.HashSet.erase (stepGoals.foldl Std.HashSet.erase allGoals)
    |>.toArray.insertionSort (compareNameNum ·.mvarId.name ·.mvarId.name) |>.toList
  let existingGoals := steps.map (·.goalBefore)
  let newSteps := changes.filterMap fun c =>
    if existingGoals.elem c.goalBefore then none
    else some { tacticString, goalBefore := c.goalBefore, goalsAfter := c.goalsAfter,
                hypothesisDependencies := c.hypothesisDependencies, spawnedGoals := orphanedGoals, position }
  return { steps := newSteps ++ steps, allGoals }

partial def visitNode (pctx : ParserContext) (ctx : ContextInfo) (info : Info) (results : List (Option ParseResult))
    : IO ParseResult := do
  let results := results.filterMap id
  let steps := results.flatMap (·.steps)
  let allGoals := Std.HashSet.ofList (results.flatMap (·.allGoals.toList))
  parseTacticInfo pctx ctx info { steps, allGoals }

def parseInfoTree (infoTree : InfoTree) (text : FileMap) (fileUri : String)
    : IO (Option ParseResult) := do
  let pctx : ParserContext := {
    infoTree
    binderCache := buildBinderCache infoTree text
    fileUri
    text
  }
  infoTree.visitM (postNode := fun ctx info _ results => visitNode pctx ctx info results)

end LeanPrism.SemanticTableau.InfoTreeParser
