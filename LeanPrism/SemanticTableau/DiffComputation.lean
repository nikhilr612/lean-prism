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
  navigationLocations : Option PreresolvedNavigationTargets := none
  deriving Inhabited, ToJson, FromJson

structure ProofObligation where
  type : RichText
  username : Option String := none
  id : String
  navigationLocations : Option PreresolvedNavigationTargets := none
  hypotheses : Array ProofContextHypothesis := #[]
  deriving Inhabited, ToJson, FromJson

structure TacticProofState where
  goals : Array ProofObligation := #[]
  hypotheses : Array ProofContextHypothesis := #[]
  deriving Inhabited, ToJson, FromJson

end LeanPrism

namespace LeanPrism.SemanticTableau

partial def diffRichText (before after : RichText) : RichText :=
  match before, after with
  | .text a, .text b => if a == b then after else after.withDiff .changed
  | .append as, .append bs =>
    if as.size == bs.size
    then .append (Array.zipWith diffRichText as bs)
    else if before.toPlainText == after.toPlainText then after else after.withDiff .changed
  | .diff _ inner, other => diffRichText inner other
  | other, .diff status inner => .diff status (diffRichText other inner)
  | _, _ => if before.toPlainText == after.toPlainText then after else after.withDiff .changed

private def diffByKey [BEq κ] [Hashable κ]
    (getKey : α → κ)
    (getType : α → RichText)
    (setType : α → RichText → α)
    (before after : Array α) : Array α :=
  let beforeByKey : Std.HashMap κ α := before.foldl (init := {}) fun m a => m.insert (getKey a) a
  let afterKeys := Std.HashSet.ofArray (after.map getKey)
  let updated := after.map fun a =>
    match beforeByKey.get? (getKey a) with
    | some b => setType a (diffRichText (getType b) (getType a))
    | none => setType a ((getType a).withDiff .added)
  let removed := before.filterMap fun a =>
    if afterKeys.contains (getKey a) then none
    else some (setType a ((getType a).withDiff .removed))
  updated ++ removed

private def diffByPosition
    (getType : α → RichText)
    (setType : α → RichText → α)
    (before after : Array α) : Array α :=
  Array.range (max before.size after.size) |>.filterMap fun i =>
    match before[i]?, after[i]? with
    | some b, some a => some (setType a (diffRichText (getType b) (getType a)))
    | none, some a => some (setType a ((getType a).withDiff .added))
    | some b, none => some (setType b ((getType b).withDiff .removed))
    | none, none => none

def TacticProofState.diff (before after : TacticProofState) : TacticProofState :=
  { hypotheses := diffByKey (·.name) (·.type) (fun h t => { h with type := t })
      before.hypotheses after.hypotheses
    goals := diffByPosition (·.type) (fun g t => { g with type := t })
      before.goals after.goals }

end LeanPrism.SemanticTableau
