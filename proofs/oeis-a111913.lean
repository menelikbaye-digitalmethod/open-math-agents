import OMAStatements.S_oeis_a111913

open OMA.S_oeis_a111913 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a111913.main := by
  intro n
  set P : ℚ⟦X⟧ := X * (-2 - 3 * X - X ^ 2 + X ^ 7 + X ^ 8 + 2 * X ^ 4)
  set Q : ℚ⟦X⟧ := (X - 1) * (X + 1) * (X ^ 8 - X ^ 4 + 1)
  let Y : Polynomial ℚ := .X
  let p := Y * (-2 - 3 * Y - Y ^ 2 + Y ^ 7 + Y ^ 8 + 2 * Y ^ 4) *
    (Y ^ 10 + Y ^ 8 + Y ^ 6 + Y ^ 4 + Y ^ 2 + 1) * (Y ^ 4 + 1)
  have e : (p : ℚ⟦X⟧) * Q = P * (X ^ 24 - 1) := by
    simp [p, Y, Q, P, ← map_ofNat Polynomial.coeToPowerSeries.ringHom]; ring
  have := congrArg (coeff (n + 24)) (show P * Q⁻¹ * (X ^ 24 - 1) = (p : ℚ⟦X⟧) by
    linear_combination (p : ℚ⟦X⟧) * PowerSeries.inv_mul_cancel Q (by simp [Q]) - Q⁻¹ * e)
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt ((by simp only [p, Y]; compute_degree : p.natDegree ≤ 23).trans_lt
      (by omega)), sub_eq_zero] at this
  exact this.symm
