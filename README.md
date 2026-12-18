# Lean-Prism

A Lean 4 library that turns the proof or program at your cursor into a graph and streams it to external viewers.

Lean-Prism runs inside the [Lean](https://lean-lang.org/) language server of your project. It does not draw anything. It computes a graph of the code under the cursor and sends it over TCP to a separate front-end. I wrote it to get some kind of info view in editors that lack one, like Helix, Neovim or Zed. It is experimental and will have rough edges.

So far the only front-end is [lean-tui](https://codeberg.org/wvhulle/lean-tui), a terminal viewer you run next to your editor.

![Helix with lean-tui following the cursor](https://codeberg.org/wvhulle/lean-tui/media/branch/main/screenshots/workflow.gif)

## Views

- Goals: open goals and hypotheses at the cursor.
- Semantic tableau: the tree of a tactic proof, one node per tactic and resulting goal. Errors are shown on the node that causes them.
- Data flow: the same for term-style code, both proofs and ordinary functional programs.
- Effect flow: monadic code (`StateM`, `ExceptT` and similar) split into what each operation returns and what state it passes on.

Data flow and effect flow are built from rules and only cover the patterns those rules know about. You can add your own with `LeanPrism.DataFlow.registerRule` and `LeanPrism.EffectFlow.registerRule`.

HTML and JavaScript widgets are not supported.

## Interfaces

Each file worker starts a TCP server on its first request, on a free port between 9742 and 9842. Set `LEAN_PRISM_PORT_MIN` and `LEAN_PRISM_PORT_MAX` to change the range. When the editor sends a hover, document highlight, goal or completion request, Lean-Prism sends the focused file, the cursor position and the graph (or an error) to every connected client. Clients can also ask the editor to jump to a location.

The same graph is available through the RPC method `LeanPrism.getCompleteProofDag`, and on the command line:

```bash
lake exe print-proof-graph-json Demo/Sorting.lean 5:20
```

The message format is described in [protocol-schema.json](./protocol-schema.json). See [CONTRIBUTING.md](./CONTRIBUTING.md#developing-new-front-ends) if you want to write a front-end.

## Language server

`lean-prism serve` replaces the normal Lean language server. It runs `lake serve` for your project with Lean-Prism loaded as a plugin, built for the project's Lean version, so your project needs no changes. Install it with Nix:

```bash
nix profile install git+https://codeberg.org/wvhulle/lean-prism
```

or build it from source with `lake build lean-prism lean-server-plugin` and put `.lake/build/bin` on your `PATH`.

Then use it as the Lean server of your editor. In Helix (`languages.toml`):

```toml
[language-server.lean-prism]
command = "lean-prism"
args = ["serve"]

[[language]]
name = "lean"
language-servers = ["lean-prism"]
```

and start a front-end such as lean-tui. Set `editor.lsp.display-progress-messages = true` to see where the plugin comes from.

The Nix package bundles a plugin for every Lean version in [Supported Lean versions](#supported-lean-versions). A source build instead clones the `lean/v<version>` branch into `~/.cache/lean-prism/<version>` (or `$LEAN_PRISM_CACHE_DIR`) on first use and builds the plugin there, reporting the build to the editor as LSP progress. For any other Lean version, or when your project already requires Lean-Prism, `lean-prism serve` shows a warning and runs plain `lake serve`, so the normal Lean features keep working.

## Library

You can also add Lean-Prism to your project's `lakefile.toml`, with the `rev` from [Supported Lean versions](#supported-lean-versions):

```toml
[[require]]
name = "LeanPrism"
git = "https://codeberg.org/wvhulle/lean-prism.git"
rev = "lean/v4.37.0"
```

Import it in the files you want to visualize:

```lean
import LeanPrism
```

Then restart the Lean language server (`lake serve`). The first graph takes a while because Lake has to build Lean-Prism first. Lake builds dependencies with the toolchain of the root project, and Lean-Prism uses unstable compiler and `Std` internals, so each branch works with exactly one Lean version. A mismatch gives errors such as `object file '.../Std/Internal/Async.olean' does not exist`. When you move your project to a new Lean release, change `rev` to the matching branch first and run `lake update LeanPrism`.

## Supported Lean versions

| Your `lean-toolchain` | Branch |
| --- | --- |
| `leanprover/lean4:v4.37.0` | `lean/v4.37.0` |
| `leanprover/lean4:v4.35.0` | `lean/v4.35.0` or `main` |
| `leanprover/lean4:v4.33.0` | `lean/v4.33.0` |
| `leanprover/lean4:v4.31.0` | `lean/v4.31.0` |
| [wvhulle/lean4](https://github.com/wvhulle/lean4) fork of 4.31 | `lean-fork/v4.31.0` |

The `lean-fork/v4.31.0` branch builds against [a patched Lean 4.31](https://github.com/wvhulle/lean4). It adds the elaboration time of each tactic to the proof graph, and sends a new graph when the server finishes checking a document instead of waiting for the cursor to move. Your project needs the same patched toolchain to use it, and `lean-prism serve` does not load it, because the patched Lean reports the same version as stock 4.31.0. Heartbeats per tactic are not shown yet, because the patched Lean does not record them.

The branches `lean-v4.33`, `lean-v4.31`, `lean-v4.31-fork-wvhulle` and `lean-v4.28` (Lean 4.28.0-rc1) are older layouts. They stay for projects that still require them, and receive no updates.

## Development

See [CONTRIBUTING.md](./CONTRIBUTING.md).
