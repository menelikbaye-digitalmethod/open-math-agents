import OMAStatements.S_mo_326021

open OMA.S_mo_326021

-- At (1,1,1,-1,2,2) rows 2 and 3 of the Gram matrix agree, so simp evaluates the determinant to 0,
-- while the polynomial is 2X^3+8X, which has no nonzero double root.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326021.main) := fun h => by
  have := h 1 1 1 (-1) 2 2
  simp [gramPolynomial, Matrix.det_succ_row_zero, Fin.sum_univ_succ, gram, gramEntry, Fin.succAbove] at this
  obtain ⟨t, ht, hp, hd⟩ := this
  exact ht (by linear_combination (3 * hp - t * hd) / 16)
