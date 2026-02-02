import Lean

namespace LeanDag

/-! ## Logging -/

/-- Cached log file path (computed once). -/
builtin_initialize logPathRef : IO.Ref String ← do
  let home := (← IO.getEnv "HOME").getD "/tmp"
  IO.mkRef s!"{home}/.cache/lean-dag.log"

/-- Log a message with monotonic timestamp (no subprocess). -/
def logToFile (msg : String) : IO Unit := do
  let path ← logPathRef.get
  let ms ← IO.monoMsNow
  let h ← IO.FS.Handle.mk path .append
  h.putStr s!"[{ms}ms] {msg}\n"

end LeanDag
