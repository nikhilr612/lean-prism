# Development Guide

An info view is a [proof assistant](https://en.wikipedia.org/wiki/Proof_assistant)-specific user interface that helps mathematicians / developers while writing proofs. The official [Lean Info-View source](https://github.com/leanprover/vscode-lean4/tree/master/lean4-infoview) does not provide much more than a list of open goals and premises.

This project goes _a bit further_ and exposes an additional TCP port. This bi-directional TCP server connection exposes data about the proof / program state that can be used to **visualize your code**.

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
lake exe print-json -v Demo/Sorting.lean 3:15
```

This will print JSON to standard output of the graph that would be sent over TCP.

Are you a Nu user?

```bash
lake exe print-json -v Demo/Sorting.lean 3:15 | from json | explore
```

## Style

- Simplify function calls that take multiple arguments by using the fact that functions like `f: a b -> c` can be written like `a.f b`.
- Do not create pass-through functions (functions that do not contain any new logic or too simple)
- No function calls with more than 3 arguments
- Avoid passing bools around to functions with multiple arguments
