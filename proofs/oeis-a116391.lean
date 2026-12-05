import OMAStatements.S_oeis_a116391

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a116391.main := by
  intro S G hS _ hG n hn
  have hT : (1 + X - 5 * X ^ 2 - 5 * X ^ 3) * G - S - X = 0 := by
    linear_combination (S + X) * hG - G * (1 + X) * hS
  have hd := congrArg (derivative ℚ) hS
  have he := congrArg (derivative ℚ) hT
  simp [Derivation.leibniz, ← map_ofNat C] at hd he
  simp only [map_ofNat] at hd he
  have E : derivative ℚ G * (2 + 2 * X - 18 * X ^ 2 - 18 * X ^ 3 + 40 * X ^ 4 + 40 * X ^ 5) +
      G * (2 - 12 * X - 30 * X ^ 2 + 40 * X ^ 3 + 80 * X ^ 4) - 2 = 0 := by
    linear_combination -2 * derivative ℚ S * hS + S * hd + 2 * (1 - 4 * X ^ 2) * he + 8 * X * hT
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := congrArg (coeff (m + 4)) E
  cases m <;> simp [mul_sub, mul_add, ← map_ofNat C, ← mul_assoc, coeff_mul_X_pow', mul_comm _ (C _),
    coeff_derivative] at this ⊢ <;> linear_combination this / 2
