import OMAStatements.S_oeis_a285835

/-! Disproof of the conjecture package of A285835 (Colin Barker, Apr 28 2017).
The denominator (1 - x)(1 + x)(1 - 2x)(1 + 2x)(1 - 2x^2) expands to 1 - 7x^2 + 14x^4 - 8x^6, so the
generating-function identity forces a(8) - 7 a(6) + 14 a(4) - 8 a(2) = 192 (the coefficient of x^8 of the
numerator), while the recurrence claimed for n > 6 says that this combination vanishes at n = 8.
(Same coefficient-comparison pattern as the merged proofs/oeis-a270079.lean.) -/

open OMA.S_oeis_a285835 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285835.main) := by
  rintro ⟨hg, -, -, hr⟩
  have el : ∀ S : PowerSeries ℚ,
      S * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) =
      C (1 : ℚ) * (S * X ^ 0) + C (-7 : ℚ) * (S * X ^ 2) + C (14 : ℚ) * (S * X ^ 4) +
        C (-8 : ℚ) * (S * X ^ 6) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 + 3 * X - X ^ 2 - 6 * X ^ 3 - 16 * X ^ 4 + 16 * X ^ 6 + 192 * X ^ 8 - 448 * X ^ 10 +
      256 * X ^ 12 : PowerSeries ℚ) =
      C (1 : ℚ) * X ^ 0 + C (3 : ℚ) * X ^ 1 + C (-1 : ℚ) * X ^ 2 + C (-6 : ℚ) * X ^ 3 +
        C (-16 : ℚ) * X ^ 4 + C (16 : ℚ) * X ^ 6 + C (192 : ℚ) * X ^ 8 + C (-448 : ℚ) * X ^ 10 +
        C (256 : ℚ) * X ^ 12 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er] at hg
  have hc := congrArg (coeff (R := ℚ) 8) hg
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at hc
  have h8 := hr 8 (by norm_num)
  norm_num at hc h8
  linarith
