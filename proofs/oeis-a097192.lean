import OMAStatements.S_oeis_a097192
import Mathlib

/-! Shortened by @AlfredMelson. Multiplying the differentiated identity by
`G * (1 - 27 * X)` lets the defining equation remove the common factor.
Extract coefficients before dividing by the rational scalar. -/

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a097192.main := by
  intro G h0 hG n hn
  have hd := congrArg (d⁄dX ℚ) hG
  have h27 : (d⁄dX ℚ) (27 : ℚ⟦X⟧) = 0 := (d⁄dX ℚ).map_natCast 27
  simp only [nsmul_eq_mul, Derivation.leibniz, Derivation.leibniz_pow, map_one, Derivation.map_one_eq_zero, map_sub, map_mul, Derivation.map_natCast, smul_eq_mul, Derivation.map_algebraMap, derivative_X, h27] at hd
  norm_num at hd
  have key : C (9 : ℚ) * d⁄dX ℚ G =
      C (216 : ℚ) * G + C (243 : ℚ) * (X * d⁄dX ℚ G) := by
    simp only [map_ofNat]
    linear_combination G * (1 - 27 * X) * hd -
      (9 * ((1 - 27 * X) * d⁄dX ℚ G - 24 * G)) * hG
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc := congrArg (coeff m) key
  simp only [map_add, coeff_C_mul, coeff_derivative] at hc
  simp only [Nat.add_sub_cancel]
  rcases m with _ | k
  · rw [coeff_zero_X_mul] at hc
    simp [h0] at hc ⊢
    linarith
  · rw [coeff_succ_X_mul, coeff_derivative] at hc
    push_cast at hc ⊢
    linarith
