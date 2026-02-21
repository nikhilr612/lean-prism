import Lean
import LeanPrism.Protocol
import LeanPrism.DiffText

namespace LeanPrism

open Lean LeanPrism.DiffText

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

structure GoalState where
  type : RichText
  username : Option String := none
  id : String
  deriving Inhabited, ToJson, FromJson

structure TacticProofState where
  goals : Array GoalState := #[]
  hypotheses : Array ProofContextHypothesis := #[]
  deriving Inhabited, ToJson, FromJson

def TacticProofState.diff (before after : TacticProofState) : TacticProofState :=
  { hypotheses := diffByKey (·.name) (·.type) (fun h t => { h with type := t })
      before.hypotheses after.hypotheses
    goals := diffByPosition (·.type) (fun g t => { g with type := t })
      before.goals after.goals }

end LeanPrism
