import OMAStatements.S_mo_484623

open DirichletCharacter

theorem OMA.solution : type_of% @OMA.S_mo_484623.main := by
  intro M N _ _ hMN χ
  ext s
  refine and_congr_right fun h0 ↦ and_congr_right fun h1 ↦ ?_
  rw [LFunction_changeLevel hMN χ (Or.inr fun h ↦ by simpa [h] using h1)]
  suffices ∀ p ∈ N.primeFactors, 1 - χ p * (p : ℂ) ^ (-s) ≠ 0 by
    simp [mul_eq_zero, Finset.prod_ne_zero_iff.mpr this]
  intro p hp he
  have pp := Nat.prime_of_mem_primeFactors hp
  have h := (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg p) (-s.re))
    (norm_le_one χ p)).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast pp.one_lt) (neg_neg_of_pos h0))
  rw [← Complex.neg_re, ← Complex.norm_natCast_cpow_of_pos pp.pos, ← norm_mul,
    ← sub_eq_zero.mp he, norm_one] at h
  exact lt_irrefl _ h
