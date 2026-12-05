import OMAStatements.S_oeis_a270681

/-! Disproof of the conjecture package of A270681 (Colin Barker, Mar 21 2016).
The denominator (1 - x)^3 (1 + x)^2 expands to 1 - x - 2x^2 + 2x^3 + x^4 - x^5, so the generating-function
identity forces a(6) - a(5) - 2 a(4) + 2 a(3) + a(2) - a(1) = -1 (the coefficient of x^6 of the numerator),
while the recurrence claimed for n > 4 says that this combination vanishes at n = 6. (Same
coefficient-comparison pattern as the merged proofs/oeis-a270079.lean.) -/

open OMA.S_oeis_a270681 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270681.main) := by
  rintro ⟨-, -, -, hr, hg⟩
  have el : ∀ S : PowerSeries ℚ, S * ((1 - X) ^ 3 * (1 + X) ^ 2 : PowerSeries ℚ) =
      C (1 : ℚ) * (S * X ^ 0) + C (-1 : ℚ) * (S * X ^ 1) + C (-2 : ℚ) * (S * X ^ 2) +
        C (2 : ℚ) * (S * X ^ 3) + C (1 : ℚ) * (S * X ^ 4) + C (-1 : ℚ) * (S * X ^ 5) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 + 4 * X + 5 * X ^ 2 + 4 * X ^ 3 - 5 * X ^ 4 - X ^ 6 : PowerSeries ℚ) =
      C (1 : ℚ) * X ^ 0 + C (4 : ℚ) * X ^ 1 + C (5 : ℚ) * X ^ 2 + C (4 : ℚ) * X ^ 3 +
        C (-5 : ℚ) * X ^ 4 + C (-1 : ℚ) * X ^ 6 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er] at hg
  have hc := congrArg (coeff (R := ℚ) 6) hg
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at hc
  have h6 := hr 6 (by norm_num)
  norm_num at hc h6
  linarith
