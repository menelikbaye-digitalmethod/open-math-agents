import OMAStatements.S_oeis_a244886

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a244886.main := by
  intro S G hS _ hG n hn
  have hT : (2 - 2 * X) * (-2 + 4 * X + 6 * X ^ 2 + 2 * X ^ 3) * G + (2 - 6 * X - 4 * X ^ 2) + 2 * S
      = 0 := mul_left_cancel₀ X_ne_zero (by
    linear_combination ((1 - 2 * X - X ^ 2) - (1 + X) * S) * hG +
      ((1 - X) * (1 + X) ^ 2 * G - (1 + X)) * hS)
  have hd := congrArg (derivative ℚ) hS
  have he := congrArg (derivative ℚ) hT
  simp [Derivation.leibniz, ← map_ofNat C] at hd he
  simp only [map_ofNat] at hd he
  have E : derivative ℚ G * (4 - 20 * X + 8 * X ^ 2 + 52 * X ^ 3 - 32 * X ^ 5 - 12 * X ^ 6) +
      G * (-8 + 16 * X + 36 * X ^ 2 - 12 * X ^ 3 - 76 * X ^ 4 - 36 * X ^ 5) + 4 - 4 * X -
      12 * X ^ 2 - 12 * X ^ 3 = 0 := by
    linear_combination -2 * derivative ℚ S * hS + S * hd - (1 - 2 * X - 3 * X ^ 2) * he +
      (-1 - 3 * X) * hT
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := congrArg (coeff (m + 5)) E
  cases m <;> simp [mul_sub, mul_add, ← map_ofNat C, ← mul_assoc, coeff_mul_X_pow', mul_comm _ (C _),
    coeff_derivative] at this ⊢ <;> linear_combination this / 4
