import Lean

open Lean Elab

/-! ## Name Filtering -/

/-- Check if pattern is a substring of s by splitting. -/
private def containsSubstr (s pattern : String) : Bool :=
  (s.splitOn pattern).length > 1

def String.isHygienic (s : String) : Bool :=
  containsSubstr s "._hyg." || containsSubstr s "._@."

def String.isUserVisible (s : String) : Bool :=
  !s.isEmpty && s != "[anonymous]" && !s.isHygienic

def String.filterName (s : String) : String :=
  if s.isUserVisible then s else ""

def String.filterNameOpt (s : String) : Option String :=
  if s.isUserVisible then some s else none

/-! ## Definition Name Extraction -/

namespace LeanDag

/-- Extract the definition name from the InfoTree by finding the enclosing command.
    Uses the same pattern as Lean's DocumentSymbol handler. -/
def getDefinitionName (tree : InfoTree) : Option String :=
  let names := tree.collectNodesBottomUp fun _ctx i _cs acc =>
    match i with
    | .ofCommandInfo ci =>
      let declId := ci.stx.getArg 1 |>.getArg 1
      let id := declId.getArg 0 |>.getId
      if id.isAnonymous then acc else id.toString :: acc
    | _ => acc
  names.head?

end LeanDag
