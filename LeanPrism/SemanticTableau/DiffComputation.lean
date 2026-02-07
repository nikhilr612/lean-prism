import Lean
import LeanPrism.Protocol
import Std.Data.HashMap
import Std.Data.HashSet

namespace LeanPrism
open Lean

structure ProofContextHypothesis where
  name : String
  type : AnnotatedTextTree
  value : Option AnnotatedTextTree := none
  id : String
  isProofTerm : Bool := false
  isTypeclassInstance : Bool := false
  isImplicit : Bool := false
  isInstance : Bool := false
  isRemoved : Bool := false
  navigationLocations : Option PreresolvedNavigationTargets := none
  deriving Inhabited, ToJson, FromJson

structure ProofObligation where
  type : AnnotatedTextTree
  username : Option String := none
  id : String
  isRemoved : Bool := false
  navigationLocations : Option PreresolvedNavigationTargets := none
  /-- Per-goal hypotheses, capturing the local context specific to this goal -/
  hypotheses : Array ProofContextHypothesis := #[]
  deriving Inhabited, ToJson, FromJson

structure TacticProofState where
  goals : Array ProofObligation := #[]
  hypotheses : Array ProofContextHypothesis := #[]
  deriving Inhabited, ToJson, FromJson

end LeanPrism

namespace LeanPrism.SemanticTableau

private inductive DiffDirection where
  | before  -- Computing diff for "before" state (will change/delete, mark removed)
  | after   -- Computing diff for "after" state (was changed/inserted)

private def DiffDirection.changedTag : DiffDirection → SubexpressionDiffTag
  | .before => .willChange
  | .after => .wasChanged

private def DiffDirection.missingTag : DiffDirection → SubexpressionDiffTag
  | .before => .willDelete
  | .after => .wasInserted

private def DiffDirection.markRemoved : DiffDirection → Bool
  | .before => true
  | .after => false

private def diffHypotheses (source target : Array ProofContextHypothesis) (dir : DiffDirection)
    : Array ProofContextHypothesis :=
  let targetIds := Std.HashSet.ofArray (target.map (·.id))
  let targetById : Std.HashMap String ProofContextHypothesis :=
    target.foldl (init := {}) fun m h => m.insert h.id h
  source.map fun h =>
    if targetIds.contains h.id then
      match targetById.get? h.id with
      | some th =>
        if h.type.toPlainText != th.type.toPlainText then
          { h with type := h.type.withDiff dir.changedTag }
        else h
      | none => h
    else if dir.markRemoved then
      { h with isRemoved := true, type := h.type.withDiff dir.missingTag }
    else
      { h with type := h.type.withDiff dir.missingTag }

private def diffGoals (source target : Array ProofObligation) (dir : DiffDirection) : Array ProofObligation :=
  let targetIds := Std.HashSet.ofArray (target.map (·.id))
  let targetById : Std.HashMap String ProofObligation :=
    target.foldl (init := {}) fun m g => m.insert g.id g
  source.map fun g =>
    if targetIds.contains g.id then
      match targetById.get? g.id with
      | some tg =>
        if g.type.toPlainText != tg.type.toPlainText then
          { g with type := g.type.withDiff dir.changedTag }
        else g
      | none => g
    else if dir.markRemoved then
      { g with isRemoved := true, type := g.type.withDiff dir.missingTag }
    else
      { g with type := g.type.withDiff dir.missingTag }

def TacticProofState.diffBefore (before after : TacticProofState) : TacticProofState :=
  { hypotheses := diffHypotheses before.hypotheses after.hypotheses .before
    goals := diffGoals before.goals after.goals .before }

def TacticProofState.diffAfter (before after : TacticProofState) : TacticProofState :=
  { hypotheses := diffHypotheses after.hypotheses before.hypotheses .after
    goals := diffGoals after.goals before.goals .after }

end LeanPrism.SemanticTableau
