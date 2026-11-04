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

`lean-prism serve` (`LeanPrismCommand.lean`) is a [Weir](https://codeberg.org/wvhulle/weir) proxy. It answers the editor's `initialize` with Lean's own capabilities, finds or builds the `lean-server-plugin` for the project's Lean version, and runs `lake serve -- --plugin=<plugin>`. The `lean-server-plugin` Lake target links `LeanPrism` and every module it imports from its dependencies into one shared library, because `lean --plugin` loads a single file. It is named `lib…_shared.so` so it does not collide with Lake's own `LeanPrism:shared` facet. Lean strips that suffix when it looks up the initializer.

To try the proxy from source:

```bash
lake build lean-prism lean-server-plugin
.lake/build/bin/lean-prism serve
```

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

Woodpecker (`.woodpecker/build.yaml`) builds `lean-prism-library` first, skipping
it when it is already in Cachix, and shares what it built with the later steps.
Each remaining flake check then runs in its own step, on every branch. Push and
manual pipelines finish by uploading newly built paths to Cachix; pull requests
run the same steps without the upload.

The steps only call `nix`. The scripting lives in `ci/*.nu` and is exposed as
flake apps. Run all the checks locally with:

```bash
nix flake check -L
```

## Release branches

Lake builds dependencies with the **root** project's toolchain and Lean imports
cannot be conditional, so one revision works with exactly one Lean version.
There is one branch per supported Lean toolchain (see
[Supported Lean versions](./README.md#supported-lean-versions)). They share one
base, `lean/v4.31.0`, and differ as little as possible:

```
lean/v4.31.0 ─┬─ lean-fork/v4.31.0
              ├─ pin 4.33.0
              └─ pin 4.35.0 ── Weir frontend (main, lean/v4.35.0)
```

- A change that works on every toolchain goes into the base, and the branches
  are rebased onto it.
- A workaround for a Lean API change is one commit at the first version that
  needs it, such as `from Lean 4.36`, and every newer branch builds on it. The
  unstable surface is `Std.Async` in `LeanPrism/TcpServer.lean`,
  `Lean.Server.*` and `Lean.Widget` in `LeanPrism/LspServer.lean`,
  `Lean.Elab.Frontend` in `LeanPrism/Elaboration.lean`, and InfoTree traversal
  in `LeanPrism/SemanticTableau/InfoTreeParser.lean`. The installed toolchain's
  `src/lean/` is the reference.
- A branch adds only its pin: `lean-toolchain` and `lake-manifest.json`.
  Manifests for releases lean4-nix does not package live in
  `Lean4NixManifests/` in the base: import the newest upstream manifest and
  override `tag`, `rev` and the toolchain `url`/`hash`.
- Elaborator changes alter graphs without breaking the build, so run
  `lake test` and check `lake exe print-proof-graph-json` on every branch, not
  just `lake build`.
- `main` is the frontend: its `lean-prism serve` is a Weir proxy, and its flake
  bundles the `lean-server-plugin` of every older branch from `flake.lock`.
  After the release branches change and are pushed, re-lock those inputs on
  `main` with `nix flake update`, and push `main` and its release branch.
- A new Lean release gets its pin (and workarounds) on top of the newest branch,
  the frontend commits move onto it, and the previous newest branch becomes a
  flake input of `main`. Update the table in [`README.md`](./README.md).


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
