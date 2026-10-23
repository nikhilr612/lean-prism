import Lake
open Lake DSL

package «lean-prism» where
  testDriver := "«lean-prism-unit-tests»"

@[default_target]
lean_lib «LeanPrism» where
  precompileModules := true
  extraDepTargets := #[`«protocol-schema-json-file»]

require «JsonSchemaToLean» from git "https://codeberg.org/wvhulle/json-schema-to-lean" @ "main"

require weir from git "https://codeberg.org/wvhulle/weir" @ "main"

target «lean-server-plugin» : Dynlib := do
  let some leanPrism ← findLeanLib? `LeanPrism
    | error "library `LeanPrism` not found"
  let ownModules ← (← leanPrism.modules.fetch).await
  let linkedModules ← ownModules.foldlM (init := OrdModuleSet.empty) fun modules mod => do
    return modules.appendArray (← (← mod.transImports.fetch).await) |>.insert mod
  let objectJobs ← linkedModules.toArray.flatMapM fun mod =>
    mod.nativeFacets true |>.mapM (·.fetch mod)
  let pluginFile := leanPrism.sharedLibFile.withFileName s!"lib{leanPrism.libName}_shared.{sharedLibExt}"
  buildLeanSharedLib leanPrism.libName pluginFile objectJobs #[] (plugin := true)

target «protocol-schema-json-file» pkg : System.FilePath := do
  inputTextFile (pkg.dir / "protocol-schema.json")

lean_lib «Test» where
  globs := #[.submodules `Test]

lean_exe «lean-prism-unit-tests» where
  root := `Test.Main
  supportInterpreter := true

lean_exe «lean-prism» where
  root := `LeanPrismCommand
  supportInterpreter := true

lean_exe «print-proof-graph-json» where
  root := `PrintProofGraphJson
  supportInterpreter := true
