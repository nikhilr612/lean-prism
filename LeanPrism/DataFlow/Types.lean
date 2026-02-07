import Lean
import LeanPrism.Protocol
import LeanPrism.Graph
import LeanPrism.NameUtils
import LeanPrism.SearchExpression
import LeanPrism.Rule

open Lean Elab Server Meta
open LeanPrism.SearchExpression (ppExprStr)

namespace LeanPrism.DataFlow

export LeanPrism (unwrapMdata)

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
  deriving Inhabited

structure EnclosingBinder where
  name : Name
  type : Expr
  deriving Inhabited

structure DecomposeResult where
  nodes : Array RuleNode
  children : Option (Array (Expr × Nat × Array EnclosingBinder)) := none
  deriving Inhabited

structure ParsedBinding where
  binding : LocalBinding
  fvarId : FVarId
  deriving Inhabited

instance : BEq ParsedBinding where
  beq b1 b2 := b1.fvarId == b2.fvarId

def getDefaultChildren (e : Expr) : Array Expr :=
  match e with
  | .app fn arg => #[fn, arg]
  | .lam _ _ body _ => #[body]
  | .letE _ _ value body _ => #[value, body]
  | .forallE _ _ body _ => #[body]
  | .mdata _ inner => #[inner]
  | .proj _ _ struct => #[struct]
  | _ => #[]

partial def hasSorry : Expr → Bool
  | .const ``sorryAx _ => true
  | .app fn arg => hasSorry fn || hasSorry arg
  | .lam _ ty body _ => hasSorry ty || hasSorry body
  | .forallE _ ty body _ => hasSorry ty || hasSorry body
  | .letE _ ty val body _ => hasSorry ty || hasSorry val || hasSorry body
  | .mdata _ inner => hasSorry inner
  | .proj _ _ struct => hasSorry struct
  | _ => false

def isCompleteExpr (e : Expr) : Bool := !hasSorry e

def bindingKindOf (decl : LocalDecl) : BindingKind :=
  match decl.binderInfo with
  | .default => if decl.value?.isSome then .letBind else .funParam
  | _ => .funParam

def formatBinding (ppCtx : PPContext) (decl : LocalDecl)
    (nav : SearchExpression.NavigationContext) : IO ParsedBinding := do
  let typeStr ← ppExprStr ppCtx decl.type
  let valueStr ← decl.value?.mapM fun v => ppExprStr ppCtx v
  let navLoc := nav.binderCache.get? decl.fvarId |>.map fun pos =>
    { definition := some { uri := nav.fileUri, position := pos } : PreresolvedNavigationTargets }
  pure {
    fvarId := decl.fvarId
    binding := {
      name := decl.userName.toString.filterName
      type := .plain typeStr
      value := valueStr.map .plain
      id := decl.fvarId.name.toString
      bindingKind := bindingKindOf decl
      isImplicit := decl.binderInfo == .implicit || decl.binderInfo == .strictImplicit
      isInstance := decl.binderInfo == .instImplicit
      navigationLocations := navLoc
    }
  }

def formatBindings (ppCtx : PPContext) (lctx : LocalContext)
    (nav : SearchExpression.NavigationContext) : IO (List ParsedBinding) :=
  lctx.foldrM (init := []) fun decl acc => do
    if decl.isAuxDecl || decl.isImplementationDetail then return acc
    return (← formatBinding ppCtx decl nav) :: acc

def bindingsToJson (bindings : Array LocalBinding) : Json :=
  .arr <| bindings.map fun b => Json.mkObj [
    ("name", b.name), ("id", b.id), ("type", b.type.toPlainText),
    ("binding_kind", match b.bindingKind with
      | .letBind => "let_bind" | .funParam => "fun_param"
      | .matchVar => "match_var" | .forVar => "for_var")
  ]

def newBindingIndices (parent child : List ParsedBinding) : Array Nat :=
  (child.zipIdx.filterMap fun (b, i) =>
    if parent.any (·.fvarId == b.fvarId) then none else some i).toArray

def isByProofTactic (tacticInfo : Elab.TacticInfo) : Bool :=
  match tacticInfo.stx with
  | .node _ kind _ =>
    let kindStr := kind.toString
    kindStr.startsWith "Lean.Parser.Tactic" || kindStr == "Lean.Parser.Command.declaration"
  | .atom _ val => val ∈ ["trivial", "assumption", "rfl", "decide"]
  | _ => false

/-- Check if syntax contains a `by` keyword indicating tactic mode. -/
private partial def hasBySyntax (stx : Syntax) : Bool :=
  match stx with
  | .atom _ val => val == "by"
  | .node _ kind args =>
    -- Check if it's a byTactic node
    kind.toString.startsWith "Lean.Parser.Term.byTactic" ||
    -- Or recursively check children
    args.any hasBySyntax
  | _ => false

/-- Check if tree is a term-mode (non-tactic) definition.
    Returns false if ANY TacticInfo is present, or if the syntax contains `by`.
    This ensures elaboration errors in tactic proofs don't cause misclassification. -/
def isTermModeTree (infoTree : InfoTree) : Bool :=
  let (hasTermInfo, hasAnyTacticInfo, hasByKeyword) :=
    infoTree.foldInfo (init := (false, false, false)) fun _ info (ht, hp, hb) =>
      let syntaxHasBy := hasBySyntax info.stx
      match info with
      | .ofTermInfo ti =>
        -- Debug: check if this term's parent syntax contains by
        let parentHasBy := ti.stx.getKind.toString.startsWith "Lean.Parser.Term.byTactic"
        (true, hp, hb || syntaxHasBy || parentHasBy)
      | .ofTacticInfo _ => (ht, true, hb || syntaxHasBy)
      | _ => (ht, hp, hb || syntaxHasBy)
  hasTermInfo && !hasAnyTacticInfo && !hasByKeyword

abbrev Rule := LeanPrism.Rule DecomposeResult

def Rule.simple (name : Name) (priority : Nat := 100)
    (appliesTo : Expr → Bool)
    (decompose : Expr → LocalContext → MetaM (Option (Array RuleNode))) : Rule :=
  { name, priority, appliesTo
    run := fun e lctx => do
      match ← decompose e lctx with
      | some nodes => return some { nodes, children := none }
      | none => return none }

def Rule.withChildren (name : Name) (priority : Nat := 100)
    (appliesTo : Expr → Bool)
    (decompose : Expr → LocalContext → MetaM (Option (Array RuleNode × Array (Expr × Nat × Array EnclosingBinder)))) : Rule :=
  { name, priority, appliesTo
    run := fun e lctx => do
      match ← decompose e lctx with
      | some (nodes, children) => return some { nodes, children := some children }
      | none => return none }

initialize registry : LeanPrism.RuleRegistry DecomposeResult ← do
  let ref ← IO.mkRef #[]
  pure { ref }

def registerRule (rule : Rule) : IO Unit := registry.register rule

end LeanPrism.DataFlow
