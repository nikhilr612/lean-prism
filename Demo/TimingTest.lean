theorem timing_rfl : 1 + 1 = 2 := by
  rfl

theorem timing_chain : ∀ n : Nat, n + 0 = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.succ_add, ih]

theorem timing_omega_light : ∀ n : Nat, n < n + 1 := by
  intro n
  omega

theorem timing_omega_heavy :
    ∀ a b c d e : Nat, a + b + c + d + e = e + d + c + b + a := by
  intro a b c d e
  omega

theorem timing_omega_heavier :
    ∀ a b c d e f g : Nat,
      a + b + c + d + e + f + g = g + f + e + d + c + b + a := by
  intro a b c d e f g
  omega

theorem timing_simp :
    ∀ (xs : List Nat), (xs ++ []).reverse.reverse = xs := by
  intro xs
  simp

theorem timing_decide : (10 : Nat) ∣ 100 := by
  decide

theorem timing_native_decide : (20 : Nat) ∣ 1000 := by
  native_decide
