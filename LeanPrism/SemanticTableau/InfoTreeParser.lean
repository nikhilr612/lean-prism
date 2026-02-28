import Lean
import Lean.Meta.Basic
import Lean.Meta.CollectMVars
import LeanPrism.Protocol
import LeanPrism.GraphError
import LeanPrism.SearchExpression
import LeanPrism.SemanticTableau.DiffComputation
import LeanPrism.NameUtils
import LeanPrism.TacticTiming

open Lean Elab Server Lean.Elab
open LeanPrism (GraphError)
open LeanPrism.SearchExpression (BinderCache NavigationContext buildBinderCache ppExprStr)
open LeanPrism.DiffText (ppExprToRichText)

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
  mvarId : MVarId
  type : LeanPrism.RichText
  username : Option String := none
  goalId : String
  hypotheses : Array LeanPrism.ProofContextHypothesis := #[]
  navigationLocations : Option LeanPrism.PreresolvedNavigationTargets := none
  deriving Inhabited

def ParsedGoal.toGoalState (g : ParsedGoal) : LeanPrism.GoalState :=
  { type := g.type, username := g.username, id := g.goalId }

instance : BEq ParsedGoal where beq g1 g2 := g1.mvarId == g2.mvarId
instance : Hashable ParsedGoal where hash g := hash g.mvarId


structure ParsedStep where
  tacticString            : String
  goalBefore              : ParsedGoal
  goalsAfter              : List ParsedGoal
  hypothesisDependencies  : List String
  position                : Lsp.Range
  elaborationTimeNs       : Nat := 0
  elaborationHeartbeats   : Nat := 0
  deriving Inhabited

structure ParseResult where
  steps    : List ParsedStep
  allGoals : Std.HashSet ParsedGoal

structure GoalChange where
  hypothesisDependencies : List String
  goalBefore             : ParsedGoal
  goalsAfter             : List ParsedGoal

def findUsedHypotheses (goalId : MVarId) (goalDecl : MetavarDecl) (mctxAfter : MetavarContext) : MetaM (List String) := do
  let some expr := mctxAfter.eAssignment.find? goalId | return []
  let fullExpr ← instantiateExprMVars expr
  let fvarIds := (collectFVars {} fullExpr).fvarIds
  return (fvarIds.filterMap goalDecl.lctx.find?).filterMap (Name.toDisplayStringOpt ·.userName) |>.toList

def findAssignedMVars (goalId : MVarId) (mctxAfter : MetavarContext) : MetaM (List MVarId) := do
  let some expr := mctxAfter.eAssignment.find? goalId | return []
  let (_, s) ← (Meta.collectMVars expr).run {}
  return s.result.toList

structure ParserContext where
  infoTree    : InfoTree
  binderCache : BinderCache
  fileUri     : String
  text        : FileMap

def formatHypothesis (ppCtx : PPContext) (hypDecl : LocalDecl) (nav : NavigationContext)
    : MetaM LeanPrism.ProofContextHypothesis := do
  let typeRich ← ppExprToRichText ppCtx hypDecl.type
  let valueRich ← hypDecl.value?.mapM fun v => ppExprToRichText ppCtx v
  let navigationLocations : Option LeanPrism.PreresolvedNavigationTargets := match nav.binderCache.get? hypDecl.fvarId with
    | some pos => some { definition := some { uri := nav.fileUri, position := pos } }
    | none => none
  return {
    name := Name.toDisplayString hypDecl.userName
    type := typeRich
    value := valueRich
    id := hypDecl.fvarId.name.toString
    isProofTerm := hypDecl.type.isProp
    isTypeclassInstance := false
    navigationLocations
  }

def formatGoal (ctx : ContextInfo) (id : MVarId) (nav : NavigationContext)
    : MetaM (Option ParsedGoal) := do
  let some decl := ctx.mctx.findDecl? id | return none
  let lctx := decl.lctx.sanitizeNames.run' {options := {}}
  let ppCtx := ctx.toPPContext lctx
  let hyps ← lctx.foldrM (init := []) fun hypDecl acc => do
    if hypDecl.isAuxDecl || hypDecl.isImplementationDetail then return acc
    let hyp ← formatHypothesis ppCtx hypDecl nav
    return hyp :: acc
  let typeRich ← ppExprToRichText ppCtx decl.type
  let username := match decl.userName with
    | .anonymous => none
    | name => some (toString name.eraseMacroScopes)
  return some {
    mvarId := id
    type := typeRich
    username
    goalId := id.name.toString
    hypotheses := hyps.toArray
  }

def filterUnassignedGoals (goals : List MVarId) (mctx : MetavarContext) : List MVarId :=
  goals.filter fun id =>
    (mctx.findDecl? id).isSome && !mctx.eAssignment.contains id && !mctx.dAssignment.contains id

def computeGoalChanges (pctx : ParserContext) (ctx : ContextInfo) (tInfo : Elab.TacticInfo)
    : MetaM (List GoalChange) := do
  let goalMVars := tInfo.goalsBefore ++ tInfo.goalsAfter
  let ppCtx := { ctx with mctx := tInfo.mctxAfter }
  let goalsBefore := filterUnassignedGoals goalMVars tInfo.mctxBefore
  let goalsAfter := filterUnassignedGoals goalMVars tInfo.mctxAfter
  let commonGoals := goalsBefore.filter goalsAfter.contains
  let uniqueBefore := goalsBefore.filter (!commonGoals.contains ·)
  let uniqueAfter := goalsAfter.filter (!commonGoals.contains ·)
  uniqueBefore.filterMapM fun goalBefore => do
    let some goalDecl := tInfo.mctxBefore.findDecl? goalBefore | return none
    let savedMCtx ← getMCtx
    setMCtx tInfo.mctxAfter
    let assignedMVars ← findAssignedMVars goalBefore tInfo.mctxAfter
    let hypothesisDependencies ← findUsedHypotheses goalBefore goalDecl tInfo.mctxAfter
    setMCtx savedMCtx
    let nav : NavigationContext := { binderCache := pctx.binderCache, fileUri := pctx.fileUri }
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

def getSourceRange (sub : Substring.Raw) (text : FileMap) : Lsp.Range :=
  { start := text.utf8PosToLspPos sub.startPos, «end» := text.utf8PosToLspPos sub.stopPos }

partial def parseTacticInfo (pctx : ParserContext) (ctx : ContextInfo) (info : Info) (acc : ParseResult)
    : MetaM ParseResult := do
  let some ctx := info.updateContext? ctx | panic! "unexpected context node"
  let .ofTacticInfo tInfo := info | return acc
  let some sub := getTacticSubstring tInfo | return acc
  let tacticString := (sub.toString.splitOn "\n").headD "" |>.trimAscii.toString
  let steps := formatRewriteSteps tInfo.stx acc.steps
  let position := getSourceRange sub pctx.text
  let changes ← computeGoalChanges pctx ctx tInfo

  if changes.isEmpty then
    let nav : NavigationContext := { binderCache := pctx.binderCache, fileUri := pctx.fileUri }
    let mut result := acc
    for goalId in tInfo.goalsAfter do
      let some goalBefore ← formatGoal ctx goalId nav | continue
      if result.allGoals.contains goalBefore then continue
      let noOpStep : ParsedStep := {
        tacticString
        goalBefore
        goalsAfter := [goalBefore]
        hypothesisDependencies := []
        position
        elaborationTimeNs := tacticElaborationTimeNs tInfo
        elaborationHeartbeats := tacticElaborationHeartbeats tInfo
      }
      result := { steps := [noOpStep] ++ result.steps, allGoals := result.allGoals.insert goalBefore }
    return result

  let currentGoals := changes.flatMap fun c => c.goalBefore :: c.goalsAfter
  let allGoals := acc.allGoals.insertMany currentGoals
  let existingGoals := steps.map (·.goalBefore)
  let newSteps := changes.filterMap fun c =>
    if existingGoals.elem c.goalBefore then none
    else some { tacticString, goalBefore := c.goalBefore, goalsAfter := c.goalsAfter,
                hypothesisDependencies := c.hypothesisDependencies, position,
                elaborationTimeNs := tacticElaborationTimeNs tInfo,
                elaborationHeartbeats := tacticElaborationHeartbeats tInfo }
  return { steps := newSteps ++ steps, allGoals }

partial def visitNode (pctx : ParserContext) (ctx : ContextInfo) (info : Info) (results : List (Option ParseResult))
    : MetaM ParseResult := do
  let results := results.filterMap id
  let steps := results.flatMap (·.steps)
  let allGoals := Std.HashSet.ofList (results.flatMap (·.allGoals.toList))
  parseTacticInfo pctx ctx info { steps, allGoals }

def parseInfoTree (infoTree : InfoTree) (text : FileMap) (fileUri : String)
    : MetaM (Except GraphError ParseResult) := do
  let pctx : ParserContext := {
    infoTree
    binderCache := buildBinderCache infoTree text
    fileUri
    text
  }
  let result? ← infoTree.visitM (postNode := fun ctx info _ results => visitNode pctx ctx info results)
  match result? with
  | some r => return .ok r
  | none => return .error .proofParsingFailed

end LeanPrism.SemanticTableau.InfoTreeParser
