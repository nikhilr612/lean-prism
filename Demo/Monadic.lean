/-! # Monadic Computation Examples

These demonstrate functional DAG visualization for do-blocks and let-bindings.
-/

/-- Safe division returning None for division by zero. -/
def divide (a b : Nat) : Option Nat :=
  if b == 0 then none else some (a / b)

/-- Safe increment returning None for 0. -/
def safeIncr (n : Nat) : Option Nat :=
  if n == 0 then none else some (n + 1)

/-- A computation demonstrating linear dataflow through let-bindings.
    This should display as a chain of nodes in the functional DAG. -/
def computation (a b c : Nat) : Option Nat := do
  let quotient ← divide a b
  let incremented ← safeIncr quotient
  let final ← divide (incremented + c) 2
  pure (final * 3)

/-- Another computation with nested calls. -/
def nestedComputation (x y : Nat) : Option Nat := do
  let a ← divide x y
  let b ← divide a (a + 1)
  let c ← safeIncr (a + b)
  pure c

/-- Example with explicit let bindings (not monadic). -/
def pureComputation (n : Nat) : Nat :=
  let doubled := n * 2
  let squared := doubled * doubled
  let final := squared + 1
  final
