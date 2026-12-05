import OMAStatements.S_oeis_a141344

open OMA.S_oeis_a141344 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a141344.main := by
  have hs : rootSeries ^ 2 = 1 + 4 * X := by
    rw [rootSeries, ← map_pow, sq, ← binomialSeries_add, add_halves, ← Nat.cast_one (R := ℚ), binomialSeries_nat]
    simp
    rfl
  have hb (n : ℕ) : ((n:ℚ)+1) * Ring.choose (2⁻¹:ℚ) (n+1) = (2⁻¹ - n) * Ring.choose (2⁻¹:ℚ) n := by
    simp [Ring.choose_eq_smul, descPochhammer_succ_right, Polynomial.smeval_mul, Nat.factorial_succ, Polynomial.smeval_natCast]
    field_simp
  have hG : generatingSeries * (3 - 8 * X + X^2) = 3 - 6 * X + X * rootSeries := by
    have : generatingSeries * (2 - X - rootSeries) = 2 - rootSeries := by
      rw [generatingSeries, mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
      rw [← map_ofNat C 2, rootSeries, ← coeff_zero_eq_constantCoeff_apply]
      norm_num [coeff_rescale, -coeff_zero_eq_constantCoeff]
    linear_combination (2 - X + rootSeries) * this + (generatingSeries - 1) * hs
  have h1 (n : ℕ) := congrArg (coeff (n+2)) hG
  simp [mul_comm generatingSeries, sub_mul, add_mul, coeff_C_mul, ← map_ofNat C 3, ← map_ofNat C 8, ← map_ofNat C 6, coeff_X_pow_mul', mul_assoc, rootSeries, coeff_rescale] at h1
  intro k
  simp only [a]
  have h2 := hb (k+1)
  have h3 := h1 k
  have h4 := h1 (k+1)
  push_cast at *
  linear_combination (4*((k:ℚ)+3)-10) * h3 + ((k:ℚ)+2) * h4 + 4^(k+2) * h2
