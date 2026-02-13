import Lean
import Lean.Util.Sorry
import LeanPrism.Protocol
import LeanPrism.Graph
import LeanPrism.NameUtils
import LeanPrism.SearchExpression
import LeanPrism.Rule
import LeanPrism.SemanticTableau.DiffComputation
import Std.Data.HashMap
import Std.Data.HashSet

open Lean Elab Server Meta
open LeanPrism.SearchExpression (ppExprStr)
open LeanPrism.SemanticTableau (diffRichText)

namespace LeanPrism.DataFlow

inductive NodeKind where
  | binding (name : Name)
  | lambda (name : Name)
  | branch (label : String)
  | condition
  | conditionPart (index : Nat)
  | matchScrutinee
  | result
  deriving Inhabited, BEq, Repr

def NodeKind.toLabel : NodeKind → String
  | .binding name => s!"let {name}"
  | .lambda name => s!"fun {name}"
  | .branch label => label
  | .condition => "condition"
  | .conditionPart i => s!"condition[{i}]"
  | .matchScrutinee => "match"
  | .result => "result"

instance : ToString NodeKind where
  toString
    | .binding _ => "binding"
    | .lambda _ => "lambda"
    | .branch _ => "branch"
    | .condition => "condition"
    | .conditionPart _ => "conditionPart"
    | .matchScrutinee => "matchScrutinee"
    | .result => "result"

def NodeKind.affectsParentStack : NodeKind → Bool
  | .conditionPart _ | .condition | .branch _ => false
  | _ => true

def NodeKind.branchLabel : NodeKind → Option String
  | .branch label => some label
  | .conditionPart i => some s!"condition {i + 1}"
  | _ => none

structure RuleNode where
  kind : NodeKind
  expr : Expr
  parentIndex : Option Nat := none
  edgeStrength : Nat := 2
  label : Option String := none
  armIndex : Option Nat := none
  patternSyntax : Option Syntax := none
  deriving Inhabited

structure EnclosingBinder where
  name : Name
  type : Expr
  deriving Inhabited

structure ChildExpr where
  expr : Expr
  parentNodeIdx : Nat
  binders : Array EnclosingBinder := #[]
  stx : Option Syntax := none
  deriving Inhabited

structure DecomposeResult where
  nodes : Array RuleNode
  children : Option (Array ChildExpr) := none
  nodeBinders : Array EnclosingBinder := #[]
  deriving Inhabited

def getDefaultChildren (e : Expr) : Array Expr :=
  match e with
  | .app fn arg => #[fn, arg]
  | .lam _ _ body _ => #[body]
  | .letE _ _ value body _ => #[value, body]
  | .forallE _ _ body _ => #[body]
  | .mdata _ inner => #[inner]
  | .proj _ _ struct => #[struct]
  | _ => #[]

def isCompleteExpr (e : Expr) : Bool := !e.hasSorry

def bindingKindOf (decl : LocalDecl) : BindingKind :=
  match decl.binderInfo with
  | .default => if decl.value?.isSome then .letBind else .funParam
  | _ => .funParam

def formatBinding (ppCtx : PPContext) (decl : LocalDecl)
    (nav : SearchExpression.NavigationContext) : MetaM LocalBinding := do
  let typeStr ← ppExprStr ppCtx decl.type
  let valueStr ← decl.value?.mapM fun v => ppExprStr ppCtx v
  let navLoc := nav.binderCache.get? decl.fvarId |>.map fun pos =>
    { definition := some { uri := nav.fileUri, position := pos } : PreresolvedNavigationTargets }
  pure {
    name := Name.toDisplayString decl.userName
    type := .plain typeStr
    value := valueStr.map .plain
    id := decl.fvarId.name.toString
    bindingKind := bindingKindOf decl
    isImplicit := decl.binderInfo == .implicit || decl.binderInfo == .strictImplicit
    isInstance := decl.binderInfo == .instImplicit
    navigationLocations := navLoc
  }

def formatBindings (ppCtx : PPContext) (lctx : LocalContext)
    (nav : SearchExpression.NavigationContext) : MetaM (List LocalBinding) :=
  lctx.foldrM (init := []) fun decl acc => do
    if !LocalDecl.isDisplayable decl then return acc
    return (← formatBinding ppCtx decl nav) :: acc

def bindingsToJson (bindings : Array LocalBinding) : Json :=
  .arr <| bindings.map fun b => Json.mkObj [
    ("name", b.name), ("id", b.id), ("type", b.type.toPlainText),
    ("binding_kind", match b.bindingKind with
      | .letBind => "let_bind" | .funParam => "fun_param"
      | .matchVar => "match_var" | .forVar => "for_var")
  ]

def newBindingIndices (parent child : List LocalBinding) : Array Nat :=
  (child.zipIdx.filterMap fun (b, i) =>
    if parent.any (·.id == b.id) then none else some i).toArray

def diffBindingsByKey (parent child : List LocalBinding) : Array LocalBinding :=
  let parentByName := parent.foldl (init := ({} : Std.HashMap String LocalBinding)) fun m b =>
    m.insert b.name b
  let childNames := child.map (·.name)
  let updated := child.toArray.map fun b =>
    match parentByName.get? b.name with
    | some pb => { b with type := diffRichText pb.type b.type }
    | none => { b with type := b.type.withDiff .added }
  let removed := parent.filterMap fun b =>
    if childNames.any (· == b.name) then none
    else some { b with type := b.type.withDiff .removed }
  updated ++ removed.toArray

def isByProofTactic (tacticInfo : Elab.TacticInfo) : Bool :=
  match tacticInfo.stx with
  | .node _ kind _ =>
    let kindStr := kind.toString
    kindStr.startsWith "Lean.Parser.Tactic" || kindStr == "Lean.Parser.Command.declaration"
  | .atom _ val => val ∈ ["trivial", "assumption", "rfl", "decide"]
  | _ => false

/-- Check if tree is a term-mode (non-tactic) definition.
    Simply checks for absence of TacticInfo anywhere in the tree.
    Position-specific detection is handled by `hasTacticInfoAtPosition` in the
    classification priority chain. -/
def isTermModeTree (infoTree : InfoTree) : Bool :=
  let hasTactic := infoTree.foldInfo (init := false) fun _ info acc =>
    match info with
    | .ofTacticInfo _ => true
    | _ => acc
  !hasTactic

abbrev Rule := LeanPrism.Rule DecomposeResult

def Rule.simple (name : Name) (priority : Nat := 100)
    (appliesTo : Expr → Bool)
    (decompose : Expr → LocalContext → Option Syntax → MetaM (Option (Array RuleNode))) : Rule :=
  { name, priority, appliesTo
    run := fun e lctx stx? => do
      match ← decompose e lctx stx? with
      | some nodes => return some { nodes, children := none }
      | none => return none }

def Rule.withChildren (name : Name) (priority : Nat := 100)
    (appliesTo : Expr → Bool)
    (decompose : Expr → LocalContext → Option Syntax → MetaM (Option (Array RuleNode × Array ChildExpr))) : Rule :=
  { name, priority, appliesTo
    run := fun e lctx stx? => do
      match ← decompose e lctx stx? with
      | some (nodes, children) => return some { nodes, children := some children }
      | none => return none }

initialize registry : LeanPrism.RuleRegistry DecomposeResult ← do
  let ref ← IO.mkRef #[]
  pure { ref }

def registerRule (rule : Rule) : IO Unit := registry.register rule

end LeanPrism.DataFlow
