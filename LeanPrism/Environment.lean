import Lean.Util.Path
import LeanPrism.Logging

/-!
# Environment Discovery

Self-contained environment discovery for lean-prism standalone mode.
Instead of relying on the caller to set up LEAN_PATH and LEAN_SYSROOT via
`lake env`, lean-prism discovers these at startup by running `lake env printenv`.
-/

namespace LeanPrism.Environment

def lakeEnvVar (varName : String) : IO (Option String) := do
  let output ← IO.Process.output {
    cmd := "lake"
    args := #["env", "printenv", varName]
  }
  if output.exitCode == 0 then
    let value := output.stdout.trimAscii.toString
    return if value.isEmpty then none else some value
  else
    return none

def discoverSysroot : IO System.FilePath := do
  match ← lakeEnvVar "LEAN_SYSROOT" with
  | some sysroot => pure ⟨sysroot⟩
  | none => Lean.findSysroot

def initEnvironment : IO Unit := do
  log! "[LeanPrism.Environment] Initializing environment..."

  let existingSysroot ← IO.getEnv "LEAN_SYSROOT"
  let existingLeanPath ← IO.getEnv "LEAN_PATH"

  let (sysroot, leanPath) ← match existingSysroot with
    | some _ =>
      log! "[LeanPrism.Environment] Using existing environment"
      pure (existingSysroot, existingLeanPath)
    | none =>
      log! "[LeanPrism.Environment] Discovering environment via `lake env printenv`..."
      let discoveredSysroot ← discoverSysroot
      let discoveredPath ← lakeEnvVar "LEAN_PATH"
      log! s!"[LeanPrism.Environment] Discovered LEAN_SYSROOT: {discoveredSysroot}"
      log! s!"[LeanPrism.Environment] Discovered LEAN_PATH: {discoveredPath}"
      pure (some discoveredSysroot.toString, discoveredPath)

  let sp := leanPath.map System.SearchPath.parse |>.getD []
  let libDir : System.FilePath := match sysroot with
    | some sr => ⟨sr⟩ / "lib" / "lean"
    | none => ⟨""⟩
  let fullPath := sp ++ [libDir]

  Lean.searchPathRef.set fullPath
  log! s!"[LeanPrism.Environment] Search path set: {fullPath}"

end LeanPrism.Environment
