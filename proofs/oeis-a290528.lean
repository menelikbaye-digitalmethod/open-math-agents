import OMAStatements.S_oeis_a290528

/-! Disproof of the conjecture package of A290528 (Colin Barker, Aug 05 2017).
The generating-function identity forces the coefficient of x^6 of (1 - x)(1 - 2x)(1 + 2x)(1 - 2x^2) A(x),
namely a(6) - a(5) - 6 a(4) + 6 a(3) + 8 a(2) - 8 a(1), to be 48, while the recurrence claimed for n > 4
says that the same combination vanishes at n = 6. (Same coefficient-comparison pattern as the merged
proofs/oeis-a270079.lean.) -/

open OMA.S_oeis_a290528 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290528.main) := by
  rintro ⟨hg, -, -, hr⟩
  have el : ∀ S : PowerSeries ℚ, S * ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) =
      C (1 : ℚ) * (S * X ^ 0) + C (-1 : ℚ) * (S * X ^ 1) + C (-6 : ℚ) * (S * X ^ 2) +
        C (6 : ℚ) * (S * X ^ 3) + C (8 : ℚ) * (S * X ^ 4) + C (-8 : ℚ) * (S * X ^ 5) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 - 2 * X ^ 2 + 10 * X ^ 3 - 28 * X ^ 4 + 48 * X ^ 6 - 32 * X ^ 7 : PowerSeries ℚ) =
      C (1 : ℚ) * X ^ 0 + C (-2 : ℚ) * X ^ 2 + C (10 : ℚ) * X ^ 3 + C (-28 : ℚ) * X ^ 4 +
        C (48 : ℚ) * X ^ 6 + C (-32 : ℚ) * X ^ 7 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er] at hg
  have hc := congrArg (coeff (R := ℚ) 6) hg
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at hc
  have h6 := hr 6 (by norm_num)
  norm_num at hc h6
  linarith
