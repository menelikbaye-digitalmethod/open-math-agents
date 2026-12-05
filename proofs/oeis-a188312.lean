import OMAStatements.S_oeis_a188312

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a188312.main := by
  intro T G hT _ hG n hn
  have t : (2 : ℚ⟦X⟧) ≠ 0 := by rw [← map_ofNat C]; simp
  have hd := congrArg (derivative ℚ) hT
  have hD := congrArg (derivative ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz, Derivation.leibniz_pow] at hd hD
  simp only [map_ofNat] at hd hD
  have hO : X * d⁄dX ℚ G - C 4 * (X ^ 1 * (X * d⁄dX ℚ G)) - C 6 * (X ^ 2 * (X * d⁄dX ℚ G)) +
      X ^ 4 * (X * d⁄dX ℚ G) + G - X ^ 1 * G - C 5 * (X ^ 2 * G) - X ^ 3 * G = 1 + X + C 2 * X ^ 2 := by
    simp only [map_ofNat]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero t t) (sub_ne_zero.2 (fun h => by simpa using congrArg constantCoeff h) : (1 - X : ℚ⟦X⟧) ≠ 0))
    linear_combination -(T * ((1 - X) * (1 - X ^ 2)) * hd -
      (2 * ((1 - X) * (1 - X ^ 2)) * d⁄dX ℚ T + T * (-1 - 2 * X + 3 * X ^ 2)) * hT) +
      2 * (1 - 5 * X - X ^ 2 + X ^ 3) * (1 + X) * (1 - X) * hD +
      2 * ((1 - 5 * X - X ^ 2 + X ^ 3) * (1 + X) + 2 * (1 + X + 2 * X ^ 2)) * hG
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have h := congrArg (coeff (k + 4)) hO
  rcases k with _ | k <;> simp [coeff_X_pow_mul', coeff_derivative, coeff_X_pow, coeff_X, coeff_one] at h ⊢ <;>
    linear_combination h
