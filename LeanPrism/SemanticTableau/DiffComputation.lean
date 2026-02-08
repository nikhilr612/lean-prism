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

private partial def diffRichText (before after : RichText) : RichText :=
  match before, after with
  | .text a, .text b =>
    if a == b then after else after.withDiff .changed
  | .append as, .append bs =>
    if as.size == bs.size then
      .append (Array.zipWith diffRichText as bs)
    else if before.toPlainText == after.toPlainText then after
    else after.withDiff .changed
  | .diff _ inner, other => diffRichText inner other
  | other, .diff status inner => .diff status (diffRichText other inner)
  | _, _ =>
    if before.toPlainText == after.toPlainText then after
    else after.withDiff .changed

private def diffHypotheses (before after : Array ProofContextHypothesis) : Array ProofContextHypothesis :=
  let beforeByName : Std.HashMap String ProofContextHypothesis :=
    before.foldl (init := {}) fun m h => m.insert h.name h
  let afterNames := Std.HashSet.ofArray (after.map (·.name))
  let markedAfter := after.map fun h =>
    match beforeByName.get? h.name with
    | some bh => { h with type := diffRichText bh.type h.type }
    | none => { h with type := h.type.withDiff .added }
  let removed := before.filterMap fun h =>
    if afterNames.contains h.name then none
    else some { h with isRemoved := true, type := h.type.withDiff .removed }
  markedAfter ++ removed

private def diffGoals (before after : Array ProofObligation) : Array ProofObligation :=
  let maxLen := max before.size after.size
  let result := Array.range maxLen |>.filterMap fun i =>
    match before[i]?, after[i]? with
    | some bg, some ag => some { ag with type := diffRichText bg.type ag.type }
    | none, some ag => some { ag with type := ag.type.withDiff .added }
    | some bg, none => some { bg with isRemoved := true, type := bg.type.withDiff .removed }
    | none, none => none
  result

def TacticProofState.diff (before after : TacticProofState) : TacticProofState :=
  { hypotheses := diffHypotheses before.hypotheses after.hypotheses
    goals := diffGoals before.goals after.goals }

end LeanPrism.SemanticTableau
