import OMAStatements.S_mo_186789

theorem c : ∀ x < 101, ∀ y < 101, 1 ≤ x → 1 ≤ y → Nat.sqrt (x^4+y^4+1) * Nat.sqrt (x^4+y^4+1) ≠ x^4+y^4+1 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_186789.main := by
  intro x y z a b e f h
  exact c x (by omega) y (by omega) a e (by rw [h, Nat.sqrt_eq', sq])
