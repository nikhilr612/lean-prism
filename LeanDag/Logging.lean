import Lean

namespace LeanDag

/-! ## Logging -/

/-- Cached log file path (computed once). -/
initialize logPathRef : IO.Ref String ← do
  let home := (← IO.getEnv "HOME").getD "/tmp"
  IO.mkRef s!"{home}/.cache/lean-dag.log"

/-- Whether to log to stderr instead of file (for CLI tools). -/
initialize logToStderrRef : IO.Ref Bool ← IO.mkRef false

/-- Enable logging to stderr (call from CLI tools). -/
def enableStderrLogging : IO Unit :=
  logToStderrRef.set true

/-- Log a message with monotonic timestamp. -/
def logToFile (msg : String) : IO Unit := do
  let toStderr ← logToStderrRef.get
  if toStderr then
    IO.eprintln s!"[log] {msg}"
  else
    let path ← logPathRef.get
    let ms ← IO.monoMsNow
    let h ← IO.FS.Handle.mk path .append
    h.putStr s!"[{ms}ms] {msg}\n"

end LeanDag
