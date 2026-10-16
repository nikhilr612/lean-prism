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
lake exe print-json Demo/Sorting.lean 5:20
```

The message format is described in [protocol-schema.json](./protocol-schema.json). See [CONTRIBUTING.md](./CONTRIBUTING.md#developing-new-front-ends) if you want to write a front-end.

## Installation

Add Lean-Prism to your project's `lakefile.toml`:

```toml
[[require]]
name = "LeanPrism"
git = "https://codeberg.org/wvhulle/lean-prism.git"
rev = "lean-v4.33"
```

Import it in the files you want to visualize:

```lean
import LeanPrism
```

Then restart the Lean language server (`lake serve`) and start a front-end such as lean-tui. The first graph takes a while because Lake has to build Lean-Prism first.

## Lean versions

Use the `rev` that matches the `lean-toolchain` of your project:

| Your `lean-toolchain` | `rev` |
| --- | --- |
| `leanprover/lean4:v4.33.0` | `lean-v4.33` |
| `leanprover/lean4:v4.31.0` | `lean-v4.31` |
| `leanprover/lean4:v4.28.0-rc1` | `lean-v4.28` |

Lake builds dependencies with the toolchain of the root project, so the `lean-toolchain` of Lean-Prism is ignored. Lean-Prism uses unstable compiler and `Std` internals, so each revision works with exactly one Lean minor version. A mismatch gives errors such as `object file '.../Std/Internal/Async.olean' does not exist`.

Avoid `rev = "main"`. It follows whatever Lean version `main` currently targets.

The [lean-v4.31-fork-wvhulle](https://codeberg.org/wvhulle/lean-prism/src/branch/lean-v4.31-fork-wvhulle) branch builds against [a patched Lean 4.31](https://github.com/wvhulle/lean4). It adds per-tactic elaboration time and heartbeats to the proof graph, and sends a new graph when the server finishes checking a document instead of waiting for the cursor to move. Your project needs the same patched toolchain to use it. Timing values are not shown yet, because Lean-Prism reads `TacticInfo` fields that the patched Lean names differently.

## Updating

```bash
lake update LeanPrism
```

If the build breaks afterwards, remove the cached package and build again:

```bash
rm -rf .lake/packages/LeanPrism
lake update LeanPrism
lake build
```

When you move your project to a new Lean release, change `rev` to the matching branch first.

## Development

See [CONTRIBUTING.md](./CONTRIBUTING.md).
