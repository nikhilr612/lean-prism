# Lean-Prism

(formerly lean-dag)

**An LSP extension for Lean4 focused on proof and program state visualization.**

Enables [Lean](https://lean-lang.org/) users to wire up a separate info view along diagnostics in their IDE if their IDE does not support an info view.

Types of representations implemented:

- Showing simple open goals and hypotheses
- Semantic tableau / tree of a Lean proof written with tactics.
- Data flow: a view similar to semantic tableau but for term-style code. This may be constructive proofs or just pure functional programming
- Effect flow: decompose monadic computations into forward (what an operation returns) and backward (what state changes are given back) components. Applies to `StateM`, `ExceptT`, and similar effect stacks.

The flow views are extensible by users and users can provide custom rules for analyzing specific patterns.

Not supported: HTML and JS-based widgets.

## Installation

You are supposed to import `LeanPrism` in your user project's `lakefile.toml` like this:

```toml
[[require]]
name = "LeanPrism"
git = "https://codeberg.org/wvhulle/lean-prism.git"
rev = "lean-v4.33"
```

Pick the `rev` that matches the `lean-toolchain` of *your* project:

| Your `lean-toolchain` | LeanPrism `rev` |
| --- | --- |
| `leanprover/lean4:v4.33.0` | `lean-v4.33` |
| `leanprover/lean4:v4.31.0` | `lean-v4.31` |
| `leanprover/lean4:v4.28.0-rc1` | `lean-v4.28` |

Lake compiles every dependency with the **root** project's toolchain, so
LeanPrism's own `lean-toolchain` is ignored when it is used as a library.
LeanPrism reaches into unstable compiler and `Std` internals to expose proof
state, and those move between releases, so a given LeanPrism revision works with
exactly one Lean minor version. Using a `rev` that does not match your toolchain
produces errors such as `object file '.../Std/Internal/Async.olean' does not
exist`.

`rev = "main"` tracks whichever Lean version `main` currently targets and will
break when that moves; prefer a `lean-v*` branch.

### Tactic timing on a patched Lean

The [`lean-v4.31-fork-wvhulle`](https://codeberg.org/wvhulle/lean-prism/src/branch/lean-v4.31-fork-wvhulle)
branch builds against [a patched Lean 4.31](https://github.com/wvhulle/lean4)
and adds what stock Lean cannot provide:

- per-tactic elaboration time and heartbeats in the proof graph, and
- pushing a new graph to the TCP clients whenever the language server finishes
  checking a document, without waiting for a cursor move.

Your project must use that patched toolchain to depend on this branch. Timing
values are not yet emitted: LeanPrism reads `TacticInfo` fields that the
patched Lean currently names differently.

## Updates

Within a release branch, this suffices to move to the latest commit.

```bash
lake update
```

If you would encounter issues down-stream:

```bash
rm -rf .lake/packages/LeanPrism
lake update
lake build
```

When you upgrade your project to a new Lean release, change the `rev` to the
matching branch from the table above before running `lake update`.

## Usage

Print a JSON representation of your proof or program by specifying file and location:

```bash
lake exe print-json Demo/Sorting.lean 5:20
```

You can import this project to visualize proofs interactively but you will need something that can make use of the additional TCP port.

If you just want to get started right away and visualize your code, you can use the companion project [`lean-tui`](https://codeberg.org/wvhulle/lean-tui). `lean-tui` is just a front-end that listens on the TCP port and visualizes your proof in the terminal.

Recording of Helix with `lean-tui` following the cursor:

![Helix with lean-tui following the cursor](https://codeberg.org/wvhulle/lean-tui/media/branch/main/screenshots/workflow.gif)

You are not required to use any editor in particular. In principle you could use VS Code or any other editor. But I recommend Neovim or Helix.

## Development

See [`./CONTRIBUTING.md`](./CONTRIBUTING.md).
