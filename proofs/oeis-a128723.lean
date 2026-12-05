import OMAStatements.S_oeis_a128723

open OMA.S_oeis_a128723 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a128723.main := by
  have h : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have hS : S * S = R := by
    rw [S, ← subst_mul h, ← binomialSeries_add, add_halves, ← Nat.cast_one (R := ℚ), binomialSeries_nat]
    simp [← coe_substAlgHom h, substAlgHom_X h]
  set A := (1 - X^2 - S) * (3+X)⁻¹ with hA
  have hB : (1 - X^2 - A*(3+X))^2 = R := by
    rw [hA, mul_assoc, PowerSeries.inv_mul_cancel, ← hS]; ring; simp [map_ofNat]
  have hO : (C 6 - C 34 * X + C 18 * X^2 + C 10 * X^3) * d⁄dX ℚ A + (C 20 - C 36 * X) * A = C 6 - C 14 * X + C 18 * X^2 - C 10 * X^3 := by
    linear_combination (norm := (simp [R, Derivation.leibniz, ← map_ofNat C]; simp only [map_ofNat]; ring1)) 2 * d⁄dX ℚ (1 - X^2 - A*(3+X)) * hB - (1 - X^2 - A*(3+X)) * congrArg (d⁄dX ℚ) hB
  intro n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := congrArg (coeff (n+4)) hO
  simp [a, ← hA, add_mul, sub_mul, mul_assoc, coeff_X_pow_mul', coeff_derivative] at this ⊢
  linarith
