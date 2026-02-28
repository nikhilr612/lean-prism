import Lean

open Lean Elab Term in
/-- Extract elapsed nanoseconds from `TacticInfo`.
    Resolves at elaboration time: uses `TacticInfo.elapsedNs` if the lean4 fork
    provides it, otherwise returns 0 (upstream Lean). -/
elab "tacticElapsedNs " ti:term : term => do
  let env ← getEnv
  if Lean.Environment.contains env `Lean.Elab.TacticInfo.elapsedNs then
    elabTerm (← `(Lean.Elab.TacticInfo.elapsedNs $ti)) (some (mkConst ``Nat))
  else
    return mkNatLit 0
