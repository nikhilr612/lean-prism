/-! # Sorting Examples

These demonstrate functional DAG visualization for pattern matching and recursion.
-/

/-- Simple expression type for demonstrating pattern matches. -/
inductive Expr where
  | num : Int → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | div : Expr → Expr → Expr
  deriving Repr

/-- Evaluate an expression with safe division.
    Pattern match should show as branching in the functional DAG. -/
def evalExpr (e : Expr) : Option Int :=
  match e with
  | .num n => some n
  | .add e1 e2 => do
    let v1 ← evalExpr e1
    let v2 ← evalExpr e2
    pure (v1 + v2)
  | .mul e1 e2 => do
    let v1 ← evalExpr e1
    let v2 ← evalExpr e2
    pure (v1 * v2)
  | .div e1 e2 => do
    let v1 ← evalExpr e1
    let v2 ← evalExpr e2
    if v2 == 0 then none else some (v1 / v2)

/-- Filter a list by a predicate. -/
def myFilter (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
    if p x then x :: myFilter p xs
    else myFilter p xs

/-- Quicksort implementation demonstrating recursive pattern matching. -/
def quickSort : List Nat → List Nat
  | [] => []
  | pivot :: rest =>
    let smaller := myFilter (· < pivot) rest
    let larger := myFilter (· ≥ pivot) rest
    quickSort smaller ++ [pivot] ++ quickSort larger
termination_by l => l.length
decreasing_by all_goals sorry

/-- Map function showing simple pattern match. -/
def myMap (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: myMap f xs

/-- FoldLeft showing accumulator pattern. -/
def myFoldl (f : β → α → β) (init : β) : List α → β
  | [] => init
  | x :: xs => myFoldl f (f init x) xs
