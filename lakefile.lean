import Lake
open Lake DSL

package «lean-prism» where
  testDriver := "«lean-prism-unit-tests»"
  -- moreLeanArgs := #["-Dlinter.all=true"] -- only if you want strict linting

@[default_target]
lean_lib «LeanPrism» where
  precompileModules := true
  extraDepTargets := #[`«protocol-schema»]


/--  ## Dependencies -/

require «json-schema-to-lean» from git "https://codeberg.org/wvhulle/json-schema-to-lean" @ "main"

/-- Target that ensures lean-prism binary is built -/
target «lean-prism-bin» pkg : System.FilePath := do
  if let some exe := pkg.findLeanExe? `«lean-prism» then
    exe.exe.fetch
  else
    error "Could not find lean-prism executable"

/-- Track protocol-schema.json as a dependency for code generation -/
target «protocol-schema» pkg : System.FilePath := do
  let path := pkg.dir / "protocol-schema.json"
  inputTextFile path

/-! ## Test Libraries -/

/-- Unit tests - no external dependencies -/
lean_lib «Tests.Unit» where
  globs := #[.one `Tests.Assertions, .submodules `Tests.Unit]

/-- Run unit tests only (fast, no external dependencies) -/
lean_exe «lean-prism-unit-tests» where
  root := `Tests.Unit.Main
  supportInterpreter := true





/-! ## Executables -/

lean_exe «lean-prism» where
  root := `Main
  supportInterpreter := true

/-- Debug tool for outputting GenericDag JSON from a file and position -/
lean_exe «print-json» where
  root := `PrintJsonMain
  supportInterpreter := true
