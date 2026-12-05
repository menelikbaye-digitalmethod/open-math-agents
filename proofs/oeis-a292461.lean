import OMAStatements.S_oeis_a292461

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a292461.main := by
  intro S G hS _ hG n hn
  have hd := congrArg (derivative ℚ) hS
  have he := congrArg (derivative ℚ) hG
  simp [Derivation.leibniz, ← map_ofNat C] at hd he
  simp only [map_ofNat] at hd he
  have E : derivative ℚ G * (4 - 8 * X - 4 * X ^ 2 - 8 * X ^ 3 + 4 * X ^ 4) +
      G * (4 + 4 * X + 12 * X ^ 2 - 8 * X ^ 3) - 12 * X ^ 2 + 4 * X ^ 3 - 4 * X ^ 4 = 0 := by
    linear_combination -2 * derivative ℚ S * hS + S * hd + 2 * ((1 - X - X ^ 2) ^ 2 - 4 * X ^ 3) * he
      - (-2 - 2 * X - 6 * X ^ 2 + 4 * X ^ 3) * hG
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := congrArg (coeff (m + 5)) E
  simp [mul_sub, mul_add, ← map_ofNat C, ← mul_assoc, coeff_mul_X_pow', mul_comm _ (C _),
    coeff_derivative] at this
  simp
  linear_combination this / 4
