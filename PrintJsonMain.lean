import LeanDag.Standalone
import LeanDag.Protocol
import LeanDag.Logging

/-!
# print-json Binary

A standalone binary that takes a filename and cursor position as arguments
and outputs the GenericDag JSON to stdout, useful for debugging without
the full LSP + TCP setup.

## Usage

```
lake exe print-json <filename> <line>:<column>
```

Position format: 1-indexed (editor style). Line 1 is the first line, column 1 is the first character.

Example:
```
lake exe print-json Demo/Basic.lean 10:5
```

The binary will convert from 1-indexed input to 0-indexed LSP positions internally.
-/

open Lean LeanDag LeanDag.Standalone

/-- Parse a position string in format "line:column" (1-indexed). -/
def parsePosition (s : String) : Option Lsp.Position := do
  let parts := s.splitOn ":"
  guard (parts.length == 2)
  let line ← parts[0]?.bind String.toNat?
  let col ← parts[1]?.bind String.toNat?
  -- Convert from 1-indexed (editor) to 0-indexed (LSP)
  guard (line > 0 && col > 0)
  return ⟨line - 1, col - 1⟩

/-- Configuration parsed from command-line arguments. -/
structure Config where
  filePath : System.FilePath
  position : Lsp.Position

/-- Parse command-line arguments. -/
def parseArgs (args : List String) : Option Config := do
  guard (args.length == 2)
  let filePath := args[0]!
  let position ← parsePosition args[1]!
  return { filePath := filePath, position }

/-- Convert a file path to a file URI. -/
def filePathToUri (path : System.FilePath) : IO String := do
  let absPath ← IO.FS.realPath path
  return s!"file://{absPath}"

def main (args : List String) : IO UInt32 := do
  -- Enable stderr logging for debug output
  LeanDag.enableStderrLogging
  match parseArgs args with
  | none =>
    IO.eprintln "Usage: print-json <filename> <line>:<column>"
    IO.eprintln ""
    IO.eprintln "Position format: 1-indexed (editor style)"
    IO.eprintln "  Line 1 is the first line"
    IO.eprintln "  Column 1 is the first character"
    IO.eprintln ""
    IO.eprintln "Example:"
    IO.eprintln "  lake exe print-json Demo/Basic.lean 10:5"
    return 1
  | some config =>
    -- Check if file exists
    let fileExists ← config.filePath.pathExists
    unless fileExists do
      IO.eprintln s!"Error: File not found: {config.filePath}"
      return 1

    IO.eprintln s!"Elaborating {config.filePath}..."

    -- Elaborate the file
    let result ← elaborateFile config.filePath config.position

    -- Check for errors
    unless elaborationSucceeded result do
      IO.eprintln "Elaboration failed with errors:"
      for err in (← getErrors result) do
        IO.eprintln s!"  {err}"
      return 1

    IO.eprintln s!"Elaboration succeeded. InfoTrees: {result.infoTrees.size}"
    IO.eprintln s!"Computing DAG at position {config.position.line + 1}:{config.position.character + 1}..."

    -- Get file URI
    let fileUri ← filePathToUri config.filePath

    -- Compute the DAG
    match ← computeDagStandalone result config.position fileUri with
    | some dag =>
      -- Output JSON to stdout (pretty-printed)
      IO.println (toJson dag).pretty
      return 0
    | none =>
      IO.eprintln s!"No DAG found at position {config.position.line + 1}:{config.position.character + 1}"
      return 1
