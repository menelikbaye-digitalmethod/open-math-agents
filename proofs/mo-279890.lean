import OMAStatements.S_mo_279890

theorem OMA.solution : type_of% @OMA.S_mo_279890.main := by
  have h : ∀ k n : ℕ, (Nat.pred^[k]) n = n - k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro n
      rw [Function.iterate_succ_apply, ih]
      simp only [Nat.pred_eq_sub_one]
      omega
  constructor
  · intro k n
    rw [h]
    omega
  constructor
  · intro k x n hx
    rw [h]
    omega
  · intro k
    simp