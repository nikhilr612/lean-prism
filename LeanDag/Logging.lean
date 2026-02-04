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

/-- Format milliseconds as HH:MM:SS.mmm (elapsed time since process start). -/
def formatElapsedTime (ms : Nat) : String :=
  let hours := ms / 3600000
  let minutes := (ms % 3600000) / 60000
  let seconds := (ms % 60000) / 1000
  let millis := ms % 1000
  let pad2 (n : Nat) := if n < 10 then s!"0{n}" else toString n
  let pad3 (n : Nat) := if n < 10 then s!"00{n}" else if n < 100 then s!"0{n}" else toString n
  s!"{pad2 hours}:{pad2 minutes}:{pad2 seconds}.{pad3 millis}"

/-- Log a message with human-readable elapsed timestamp. -/
def log (msg : String) : IO Unit := do
  let toStderr ← logToStderrRef.get
  if toStderr then
    IO.eprintln msg
  else
    let path ← logPathRef.get
    let ms ← IO.monoMsNow
    let h ← IO.FS.Handle.mk path .append
    h.putStr s!"[{formatElapsedTime ms}] {msg}\n"

end LeanDag
