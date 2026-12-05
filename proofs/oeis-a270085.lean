import OMAStatements.S_oeis_a270085

/-! Disproof of the conjecture package of A270085 (Colin Barker, Mar 11 2016): the recurrence is claimed from too
small an index. The generating-function identity fixes the coefficient of x^10 of D(x) A(x) to be the
numerator coefficient 4, while the recurrence at n = 10 says that the same combination vanishes.
(Same coefficient-comparison pattern as the merged proofs/oeis-a270079.lean.) -/

open OMA.S_oeis_a270085 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270085.main) := by
  rintro ⟨-, -, -, hr, hg⟩
  have el : ∀ S : PowerSeries ℚ, S * ((1 - X)^4 * (1 + X)^3 : PowerSeries ℚ) =
      C (1 : ℚ) * (S * X ^ 0) + C (-1 : ℚ) * (S * X ^ 1) + C (-3 : ℚ) * (S * X ^ 2) + C (3 : ℚ) * (S * X ^ 3) + C (3 : ℚ) * (S * X ^ 4) + C (-3 : ℚ) * (S * X ^ 5) + C (-1 : ℚ) * (S * X ^ 6) + C (1 : ℚ) * (S * X ^ 7) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 + 4 * X + 2 * X ^ 2 + 24 * X ^ 3 - 3 * X ^ 4 + 4 * X ^ 6 + 4 * X ^ 7 - 8 * X ^ 8 + 4 * X ^ 10 : PowerSeries ℚ) =
      C (1 : ℚ) * X ^ 0 + C (4 : ℚ) * X ^ 1 + C (2 : ℚ) * X ^ 2 + C (24 : ℚ) * X ^ 3 + C (-3 : ℚ) * X ^ 4 + C (4 : ℚ) * X ^ 6 + C (4 : ℚ) * X ^ 7 + C (-8 : ℚ) * X ^ 8 + C (4 : ℚ) * X ^ 10 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er] at hg
  have hc := congrArg (coeff (R := ℚ) 10) hg
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at hc
  have hm := hr 10 (by norm_num)
  norm_num at hc hm
  linarith
