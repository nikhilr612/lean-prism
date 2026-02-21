import Lean
import LeanPrism.Protocol
import Std.Data.HashMap
import Std.Data.HashSet

namespace LeanPrism.DiffText

open Lean Elab Server LeanPrism

partial def diffRichText (before after : RichText) : RichText :=
  match before, after with
  | .text a, .text b => if a == b then after else after.withDiff .changed
  | .append as_, .append bs =>
    if as_.size == bs.size
    then .append (Array.zipWith diffRichText as_ bs)
    else if before.toPlainText == after.toPlainText then after else after.withDiff .changed
  | .diff _ inner, other => diffRichText inner other
  | other, .diff status inner => .diff status (diffRichText other inner)
  | _, _ => if before.toPlainText == after.toPlainText then after else after.withDiff .changed

def diffByKey [BEq κ] [Hashable κ]
    (getKey : α → κ)
    (getType : α → RichText)
    (setType : α → RichText → α)
    (before after : Array α) : Array α :=
  let beforeByKey : Std.HashMap κ α := before.foldl (init := {}) fun m a => m.insert (getKey a) a
  let afterKeys := Std.HashSet.ofArray (after.map getKey)
  let updated := after.map fun a =>
    match beforeByKey.get? (getKey a) with
    | some b => setType a (diffRichText (getType b) (getType a))
    | none => setType a ((getType a).withDiff .added)
  let removed := before.filterMap fun a =>
    if afterKeys.contains (getKey a) then none
    else some (setType a ((getType a).withDiff .removed))
  updated ++ removed

def diffByPosition
    (getType : α → RichText)
    (setType : α → RichText → α)
    (before after : Array α) : Array α :=
  Array.range (max before.size after.size) |>.filterMap fun i =>
    match before[i]?, after[i]? with
    | some b, some a => some (setType a (diffRichText (getType b) (getType a)))
    | none, some a => some (setType a ((getType a).withDiff .added))
    | some b, none => some (setType b ((getType b).withDiff .removed))
    | none, none => none

def diffBindingsByKey (parent child : Array LocalBinding) : Array LocalBinding :=
  diffByKey (·.name) (·.type) (fun b t => { b with type := t }) parent child

private partial def collectFlatParts (fmt : Std.Format) : Array Std.Format :=
  match fmt with
  | .append a b => collectFlatParts a ++ collectFlatParts b
  | .nil => #[]
  | .nest _ inner => collectFlatParts inner
  | .align _ => #[]
  | other => #[other]

private partial def formatToRichTextCore : Std.Format → RichText
  | .text s => .text s
  | .line => .text " "
  | .nil => .text ""
  | .align _ => .text ""
  | .nest _ inner => formatToRichTextCore inner
  | .group inner _ => wrapParts (collectFlatParts inner)
  | .tag _ inner => wrapParts (collectFlatParts inner)
  | .append a b => wrapParts (collectFlatParts a ++ collectFlatParts b)
where
  wrapParts (parts : Array Std.Format) : RichText :=
    match parts with
    | #[] => .text ""
    | #[single] => formatToRichTextCore single
    | _ =>
      let children := parts.map formatToRichTextCore
      match children with
      | #[] => .text ""
      | #[single] => single
      | _ => .append children

def formatToRichText (fmt : Std.Format) : RichText :=
  formatToRichTextCore fmt

def ppExprToRichText (ppCtx : PPContext) (e : Expr) : MetaM RichText := do
  Meta.withMCtx ppCtx.mctx do
    Meta.withLCtx' ppCtx.lctx do
      return formatToRichText (← Meta.ppExpr e)

end LeanPrism.DiffText
