import OMAStatements.S_oeis_a052731

-- root = 1 - X - 2 X^2 M for the Motzkin series M = 1 + X M + X^2 M^2 (coefficientwise by simp),
-- and expectedSeries = X (M - 1 - X M); both equations then follow by linear_combination.
open PowerSeries OMA.S_oeis_a052731 in
theorem OMA.solution : type_of% @OMA.S_oeis_a052731.main := by
  set M : ℚ⟦X⟧ := mk (motzkin ·)
  simp only [map_ofNat]
  exact ⟨1 - X - 2 * X ^ 2 * M, by simp,
    by linear_combination -4 * X ^ 2 * (by ext (_ | _ | n) <;> simp [M, motzkin, coeff_X_pow_mul',
      coeff_mul _ M, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range] :
        M = 1 + X * M + X ^ 2 * (M * M)),
    by linear_combination 2 * X * (by ext (_ | _ | n) <;> simp [expectedSeries, M, motzkin,
      coeff_X_pow_mul'] : expectedSeries = X * (M - 1 - X * M))⟩
