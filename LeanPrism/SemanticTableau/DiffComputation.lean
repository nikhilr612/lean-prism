import Lean
import LeanPrism.Protocol
import Std.Data.HashMap
import Std.Data.HashSet

namespace LeanPrism
open Lean

structure ProofContextHypothesis where
  name : String
  type : RichText
  value : Option RichText := none
  id : String
  isProofTerm : Bool := false
  isTypeclassInstance : Bool := false
  isImplicit : Bool := false
  isInstance : Bool := false
  isRemoved : Bool := false
  navigationLocations : Option PreresolvedNavigationTargets := none
  deriving Inhabited, ToJson, FromJson

structure ProofObligation where
  type : RichText
  username : Option String := none
  id : String
  isRemoved : Bool := false
  navigationLocations : Option PreresolvedNavigationTargets := none
  hypotheses : Array ProofContextHypothesis := #[]
  deriving Inhabited, ToJson, FromJson

structure TacticProofState where
  goals : Array ProofObligation := #[]
  hypotheses : Array ProofContextHypothesis := #[]
  deriving Inhabited, ToJson, FromJson

end LeanPrism

namespace LeanPrism.SemanticTableau

private def diffHypotheses (before after : Array ProofContextHypothesis) : Array ProofContextHypothesis :=
  let beforeIds := Std.HashSet.ofArray (before.map (·.id))
  let afterIds := Std.HashSet.ofArray (after.map (·.id))
  let beforeById : Std.HashMap String ProofContextHypothesis :=
    before.foldl (init := {}) fun m h => m.insert h.id h
  let markedAfter := after.map fun h =>
    if beforeIds.contains h.id then
      match beforeById.get? h.id with
      | some bh =>
        if h.type.toPlainText != bh.type.toPlainText then
          { h with type := h.type.withDiff .changed }
        else h
      | none => h
    else
      { h with type := h.type.withDiff .added }
  let removed := before.filterMap fun h =>
    if afterIds.contains h.id then none
    else some { h with isRemoved := true, type := h.type.withDiff .removed }
  markedAfter ++ removed

private def diffGoals (before after : Array ProofObligation) : Array ProofObligation :=
  let beforeIds := Std.HashSet.ofArray (before.map (·.id))
  let afterIds := Std.HashSet.ofArray (after.map (·.id))
  let beforeById : Std.HashMap String ProofObligation :=
    before.foldl (init := {}) fun m g => m.insert g.id g
  let markedAfter := after.map fun g =>
    if beforeIds.contains g.id then
      match beforeById.get? g.id with
      | some bg =>
        if g.type.toPlainText != bg.type.toPlainText then
          { g with type := g.type.withDiff .changed }
        else g
      | none => g
    else
      { g with type := g.type.withDiff .added }
  let removed := before.filterMap fun g =>
    if afterIds.contains g.id then none
    else some { g with isRemoved := true, type := g.type.withDiff .removed }
  markedAfter ++ removed

def TacticProofState.diff (before after : TacticProofState) : TacticProofState :=
  { hypotheses := diffHypotheses before.hypotheses after.hypotheses
    goals := diffGoals before.goals after.goals }

end LeanPrism.SemanticTableau
