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
rev = "main"
```

## Updates

Normally, this should suffice when you use this project as a library and want to update to the latest commit.

```bash
lake update
```

If you would encounter issues down-stream:

```bash
rm -rf .lake/packages/LeanPrism
lake update
lake build
```

## Usage

Print a JSON representation of your proof or program by specifying file and location:

```bash
lake exe print-json Demo/Sorting.lean 3:15
```

You can import this project to visualize proofs interactively but you will need something that can make use of the additional TCP port.

If you just want to get started right away and visualize your code, you can use the companion project [`lean-tui`](https://codeberg.org/wvhulle/lean-tui). `lean-tui` is just a front-end that listens on the TCP port and visualizes your proof in the terminal.

Recording of Helix with `lean-tui` following the cursor:

![Helix with lean-tui following the cursor](https://codeberg.org/wvhulle/lean-tui/media/branch/main/screenshots/workflow.gif)

You are not required to use any editor in particular. In principle you could use VS Code or any other editor. But I recommend Neovim or Helix.

## Development

See [`./CONTRIBUTING.md`](./CONTRIBUTING.md).
