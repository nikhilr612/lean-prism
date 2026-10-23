# Development Guide

An info view is a [proof assistant](https://en.wikipedia.org/wiki/Proof_assistant)-specific user interface that helps mathematicians / developers while writing proofs. The official [Lean Info-View source](https://github.com/leanprover/vscode-lean4/tree/master/lean4-infoview) does not provide much more than a list of open goals and premises.

This project goes _a bit further_ and exposes an additional TCP port. This bi-directional TCP server connection exposes data about the proof / program state that can be used to **visualize your code**.

## Tests

Tests are supposed to break when you write them because of the bug you are trying to debug. If nothing breaks, but you are application has a bug, your test logic is wrong.

Run all unit tests with:

```lean
lake test
```

Pay attention to the test assertions and check if they are actually relevant. They should not only test implementation-specific logic but primarily focus on what is shown to the user in the UI. When in doubt, on what the user can see, have a look at the source code of [`lean-tui`](https://codeberg.org/wvhulle/lean-tui)

Normally, integration tests are not requires to be run. They may take too long and offer little benefit at this stage (unless you change LSP-related code).

## How Does It Work?

All the logic is build around a custom RPC server method. Lean allows users to specify user-space RPC server methods with an attribute.

The TCP server is initialized lazily upon the first user interaction with the Lean LSP.

## Developing New Front-Ends

To be able to build a front-end on top of library, you need to connect with the TCP port used use the RPC-JSON protocol to speak with it.

The format of the RPC-JSON sent out by this RPC server method is documented in [`protocol-schema.json`](./protocol-schema.json).
The JSON schema file in this repo can be used for automatic code-generation of safe APIs (in Rust, JavaScript, or other languages that support this). See for example [`typify`](https://docs.rs/typify/latest/typify/).

**Important**: specify the hash of this repository to make sure you are affected by schema updates.
Follow the JSON schema in this repository closely when writing code. Open an issue if changes are required.

## Development on Back-End

You can debug graph generation using the binary:

```bash
lake exe print-proof-graph-json Demo/Sorting.lean 5:20
```

This will print JSON to standard output of the graph that would be sent over TCP.

Are you a Nu user?

```bash
lake exe print-proof-graph-json Demo/Sorting.lean 5:20 | from json | explore
```

### Tracing

LeanPrism uses Lean's built-in trace infrastructure. Enable tracing in any Lean file with:

```lean
set_option trace.LeanPrism true
set_option trace.LeanPrism.server true
set_option trace.LeanPrism.dag true
```

Traces appear in the Lean infoview in VSCode or in elaboration messages.


## Continuous Integration

Woodpecker (`.woodpecker/build.yaml`) builds each flake check in its own step,
on `main` and every `lean-v*` branch. Run them all locally with:

```bash
nix flake check -L
```

## Supporting a New Lean Release

Lake builds dependencies with the **root** project's toolchain and Lean imports
cannot be conditional, so one revision works with exactly one Lean minor
version. Each minor gets a `lean-v<minor>` branch, so fixes can be backported.

To move `main` to a new release:

1. `jj bookmark create lean-v<old> -r main && jj git push --bookmark lean-v<old>`
2. `elan toolchain install leanprover/lean4:v<new>.0`, write it to
   `lean-toolchain`, then `lake update`.
3. Build and fix the breakage. The unstable surface is `Std.Async` in
   `LeanPrism/TcpServer.lean`, `Lean.Server.*` and `Lean.Widget` in
   `LeanPrism/LspServer.lean`, `Lean.Elab.Frontend` in
   `LeanPrism/Elaboration.lean`, and InfoTree traversal in
   `LeanPrism/SemanticTableau/InfoTreeParser.lean`. The installed toolchain's
   `src/lean/` is the reference.
4. Elaborator changes alter graphs without breaking the build, so run `lake test`
   and check `lake exe print-proof-graph-json`, not just `lake build`.
5. If [lean4-nix](https://github.com/lenianiva/lean4-nix/tree/main/manifests)
   has no manifest for the new tag yet, add
   `Lean4NixManifests/v<new>.nix`: import the newest upstream manifest
   and override `tag`, `rev` and the toolchain `url`/`hash`. Then run
   `nix flake check -L`.
6. Cut `lean-v<new>`, update the table in [`README.md`](./README.md), and build a
   throwaway downstream project pinning the new toolchain.


## Refactoring

For writing YAML based AST-Grep rules you can use:

```bash
sg --debug-query=ast -p "def x := 1" -l lean
```


## Style

- Simplify function calls that take multiple arguments by using the fact that functions like `f: a b -> c` can be written like `a.f b`.
- Do not create pass-through functions (functions that do not contain any new logic or too simple)
- No function calls with more than 3 arguments
- Avoid passing bools around to functions with multiple arguments
- Do not create section headers using block comments
- Do not add redundant comments and strictly use good variable and function naming instead of comments
