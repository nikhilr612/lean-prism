import Lean

open Lean Elab Term in
/-- Extract elaboration wall-clock time in nanoseconds from `TacticInfo`.
    Returns 0 on upstream Lean where the field does not exist. -/
elab "tacticElaborationTimeNs " ti:term : term => do
  let env ← getEnv
  if Lean.Environment.contains env `Lean.Elab.TacticInfo.elaborationTimeNs then
    elabTerm (← `(Lean.Elab.TacticInfo.elaborationTimeNs $ti)) (some (mkConst ``Nat))
  else
    return mkNatLit 0

open Lean Elab Term in
/-- Extract elaboration heartbeats from `TacticInfo`.
    Returns 0 on upstream Lean where the field does not exist. -/
elab "tacticElaborationHeartbeats " ti:term : term => do
  let env ← getEnv
  if Lean.Environment.contains env `Lean.Elab.TacticInfo.elaborationHeartbeats then
    elabTerm (← `(Lean.Elab.TacticInfo.elaborationHeartbeats $ti)) (some (mkConst ``Nat))
  else
    return mkNatLit 0
