import Lean

open Lean Elab

/-! ## Name Filtering Using Built-in Predicates -/

def Name.isDisplayable (n : Name) : Bool :=
  !n.isAnonymous && !n.hasMacroScopes && !n.isInaccessibleUserName

def Name.toDisplayString (n : Name) : String :=
  if Name.isDisplayable n then n.toString else ""

def Name.toDisplayStringOpt (n : Name) : Option String :=
  if Name.isDisplayable n then some n.toString else none

def LocalDecl.isDisplayable (decl : LocalDecl) : Bool :=
  !decl.isAuxDecl && !decl.isImplementationDetail && Name.isDisplayable decl.userName

def String.isDisplayableName (s : String) : Bool :=
  !s.isEmpty && s != "[anonymous]" && !s.contains "._hyg." &&
  !s.contains "._@." && !s.contains '✝'

/-- Check if a name follows the elaborator's synthetic parameter naming pattern.
    Lean may represent these as:
    - Name.num: "x.1", "a.2"
    - Name.str: "x_1", "a_2"
    - Hygienic names: "x._@.Module._hyg.N" -/
def String.isSyntheticParamName (s : String) : Bool :=
  let singleLetterSynthetic := s == "x" || s == "a"
  let underscorePattern := (s.startsWith "x_" || s.startsWith "a_") && (s.drop 2).all Char.isDigit
  let dotNumPattern := (s.startsWith "x." || s.startsWith "a.") && (s.drop 2).all Char.isDigit
  let compilerGenerated := s.startsWith "__"
  singleLetterSynthetic || underscorePattern || dotNumPattern || compilerGenerated ||
  s.contains "._hyg." || s.contains "._@."

/-! ## Definition Name Extraction -/

namespace LeanPrism

/-- Extract the block name from ContextInfo's parentDecl field.
    This is position-aware and returns the name of the enclosing declaration. -/
def getBlockNameFromContext (ctx : Elab.ContextInfo) : Option String :=
  ctx.parentDecl?.map (·.toString)

/-- Extract the block name from the InfoTree by finding the enclosing command.
    Falls back to command syntax parsing if parentDecl is not available. -/
def getBlockName (tree : InfoTree) : Option String :=
  let names := tree.collectNodesBottomUp fun ctx i _cs acc =>
    match i with
    | .ofTermInfo _ =>
      match ctx.parentDecl? with
      | some name => if name.isAnonymous then acc else name.toString :: acc
      | none => acc
    | .ofCommandInfo ci =>
      let declId := ci.stx.getArg 1 |>.getArg 1
      let id := declId.getArg 0 |>.getId
      if id.isAnonymous then acc else id.toString :: acc
    | _ => acc
  names.head?

/-- Extract the block kind (theorem, lemma, definition, etc.) from the InfoTree.
    Returns the last component of the syntax kind name. -/
def getBlockKind (tree : InfoTree) : Option String :=
  let kinds := tree.collectNodesBottomUp fun _ctx i _cs acc =>
    match i with
    | .ofCommandInfo ci =>
      let declStx := ci.stx.getArg 1
      let kindName := declStx.getKind.toString
      match kindName.splitOn "." |>.getLast? with
      | some kind => kind :: acc
      | none => acc
    | _ => acc
  kinds.head?

end LeanPrism
