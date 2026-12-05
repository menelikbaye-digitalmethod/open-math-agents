import OMAStatements.S_oeis_a224898

open PowerSeries Finset OMA.S_oeis_a224898 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a224898.main) := by
  intro h
  have z (p : ℕ) : Nat.card (Parts 1 p) = 0 := by
    apply Nat.card_eq_zero.mpr
    left
    refine ⟨fun ⟨l,g,s,_⟩ => ?_⟩
    cases l with
    | nil => simp at s
    | cons x l => simp [gaps] at g; simp at s; omega
  have c : coeff 2 signedGF = -1 := by
    norm_num [signedGF, coeff_mk, Finset.sum_range_succ, summand, ray,
      coeff_C_mul, coeff_mul, Finset.Nat.antidiagonal_succ, coeff_X_pow,
      coeff_zero_eq_constantCoeff]
    rw [invOneSubPow_val_succ_eq_mk_add_choose ℤ 0, ← coeff_zero_eq_constantCoeff, coeff_mk]
    decide
  have e := h 1
  norm_num [c,z] at e
