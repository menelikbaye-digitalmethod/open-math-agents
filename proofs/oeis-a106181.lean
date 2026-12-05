import OMAStatements.S_oeis_a106181

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a106181.main := by
  intro S c G hSq _ hc hG n hn
  have t : (2 : ℚ⟦X⟧) ≠ 0 := by rw [← map_ofNat C]; simp
  have hR : 2 * X ^ 2 * G = (1 + X) * S - 1 - X - 2 * X ^ 2 :=
    mul_left_cancel₀ t (by linear_combination (2 * X ^ 2) * hG - (1 + 2 * X - S) * hc - hSq)
  have hS := congrArg (derivative ℚ) hSq
  have hD := congrArg (derivative ℚ) hR
  simp [← map_ofNat C, Derivation.leibniz, Derivation.leibniz_pow] at hS hD
  simp only [map_ofNat] at hS hD
  have hO : X * d⁄dX ℚ G + X ^ 1 * (X * d⁄dX ℚ G) + C 4 * (X ^ 2 * (X * d⁄dX ℚ G)) +
      C 4 * (X ^ 3 * (X * d⁄dX ℚ G)) + C 2 * G + X ^ 1 * G + C 4 * (X ^ 2 * G) =
      C 3 * X ^ 1 - C 2 * X ^ 2 := by
    simp only [map_ofNat]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero t t) (pow_ne_zero 2 (X_ne_zero (R := ℚ))))
    linear_combination 2 * (1 + X) * (1 + 4 * X ^ 2) * X * hD - 2 * (X + 4 * X ^ 2 + 8 * X ^ 3) * hR +
      (1 + X) ^ 2 * X * (S * hS - 2 * d⁄dX ℚ S * hSq)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have h := congrArg (coeff (k + 3)) hO
  rcases k with _ | k <;> simp [coeff_X_pow_mul', coeff_derivative, coeff_X_pow] at h ⊢ <;>
    linear_combination h
