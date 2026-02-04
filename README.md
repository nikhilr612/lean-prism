# Lean DAG LSP

**A terminal-only LSP for Lean4 focused on proof and program state visualisation.** Enables [Lean](https://lean-lang.org/) users to wire up a separate info view along diagnostics in their IDE if their IDE does not support an info view.

An info view is a [proof assistant](https://en.wikipedia.org/wiki/Proof_assistant)-specific user interface that helps mathematicians / developers while writing proofs. See also, the official [Lean Info-View source](https://github.com/leanprover/vscode-lean4/tree/master/lean4-infoview). This project goes a bit further and exposes an additional server of a TCP port. This bi-directional TCP server connection exposes data about the proof / program state that can be used to visualize your code.

Screenshot:

![](./screenshot.png)

Types of representations implemented:

- Showing simple open goals and hypotheses
- Semantic tableau / tree of a Lean proof written with tactics.
- Data flow: a view similar to semantic tableau but for term-style code. This may be constructive proofs or just pure functional programming
- Effect flow: a flow similar to how Aeneas analyzes Rust programs. It computes the forward and backward effects for stateful (or monadic in general) computations.

The flow views are extensible by users and users can provide custom rules for analyzing specific patterns.

Not supported: HTML and JS-based widgets.

## Installation

You are supposed to import `LeanDag` in your user project's `lakefile.toml` like this:

```toml
[[require]]
name = "LeanDag"
git = "https://github.com/wvhulle/lean-dag.git"
rev = "main"
```

## Usage (for Normal Users)

You need something that can run this library as an LSP server.

See the documentation on [`lean-tui`](https://codeberg.org/wvhulle/lean-tui) for an example on how to use this library.

## Usage (for Developers)

To be able to build a front-end on top of library, you need to connect with the TCP port used use the RPC-JSON protocol to speak with it.

The format of the RPC-JSON sent out by this RPC server method is documented in [`protocol-schema.json`](./protocol-schema.json).
The JSON schema file in this repo can be used for automatic code-generation of safe APIs (in Rust, JavaScript, or other languages that support this). See for example [`typify`](https://docs.rs/typify/latest/typify/). **Important**: specify the hash of this repository to make sure you are affected by schema updates.

## How Does It Work?

All the logic is build around a custom RPC server method. Lean allows users to specify user-space RPC server methods with an attribute.

The TCP server is initialized lazily upon the first user interaction with the Lean LSP.
