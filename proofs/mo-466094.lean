import OMAStatements.S_mo_466094

open OMA.S_mo_466094 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_466094.main := by
  intro k
  by_cases hk : k ≤ 4
  · interval_cases k <;>
      simp only [coeff_add, coeff_one, coeff_ofNat_mul, coeff_X, coeff_X_pow] <;>
      decide +kernel
  have stable (j : ℕ) (hj : 4 ≤ j) : ball 2 j = Finset.univ := by
    induction j, hj using Nat.le_induction with
    | base => decide +kernel
    | succ n _ ih => simp [ball, ih]
  simp only [sphere, if_neg (show k ≠ 0 by omega), stable k (by omega),
    stable (k - 1) (by omega), Finset.sdiff_self, Finset.card_empty, coeff_add,
    coeff_one, coeff_ofNat_mul, coeff_X, coeff_X_pow]
  split_ifs <;> omega
