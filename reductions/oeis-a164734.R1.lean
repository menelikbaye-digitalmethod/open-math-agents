import OMAStatements.S_oeis_a164734

-- Reduction oeis-a164734.R1 of A164734: Number of n-digit cycles of length 2 under the Kaprekar map A151949.
-- Credit: @shunendo181-boop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The structure follows the literature cited in the statement: the 2-cycles of the Kaprekar map are
classified into explicit families (Mayne, Shapiro and Van Cott), and Dolan showed the list is
complete; together they give Kimura's generating function
`x^5 + x^13/(1-x^2) + x^16/((1-x^7)(1-x^9)(1-x^14))`.
`H1` is the lower bound (existence of the families) and `H2` the upper bound (completeness), both
stated coefficientwise against Kimura's series in `ℚ⟦X⟧`.

Proved here, from `H1` and `H2`: the series of `a` equals Kimura's series, so it satisfies Kimura's
identity with the denominators cleared; Wu's generating function follows by the polynomial identity
`N_K · D_W = N_W · D_K` (cancelling `D_K`, which has constant term 1); and Wu's recurrence for
`n > 41` is the vanishing of the `n`-th coefficient of `A · D_W - N_W`.
-/

namespace OMA.R_oeis_a164734_R1

open OMA.S_oeis_a164734 PowerSeries

/-- Existence (Mayne, Shapiro and Van Cott): the explicit families of Kaprekar 2-cycles supply at
least as many `n`-digit 2-cycles as the `n`-th coefficient of Kimura's generating function
`x^5 + x^13/(1-x^2) + x^16/((1-x^7)(1-x^9)(1-x^14))`. -/
def H1 : Prop :=
  ∀ n : ℕ, coeff n ((X : ℚ⟦X⟧) ^ 5 + X ^ 13 * (1 - X ^ 2)⁻¹ +
      X ^ 16 * ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹) ≤ (a n : ℚ)

/-- Completeness (Dolan): there are no `n`-digit 2-cycles beyond those families, i.e. at most the
`n`-th coefficient of Kimura's generating function. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n : ℚ) ≤ coeff n ((X : ℚ⟦X⟧) ^ 5 + X ^ 13 * (1 - X ^ 2)⁻¹ +
      X ^ 16 * ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹)

lemma inv_cancel_one_sub (k : ℕ) (hk : 0 < k) : (1 - (X : ℚ⟦X⟧) ^ k)⁻¹ * (1 - X ^ k) = 1 := by
  apply PowerSeries.inv_mul_cancel
  simp [map_sub, constantCoeff_X, zero_pow hk.ne']

lemma gf_kimura (F : ℚ⟦X⟧) (hF : F = X ^ 5 + X ^ 13 * (1 - X ^ 2)⁻¹ +
      X ^ 16 * ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹) :
    F * ((1 - X ^ 2) * (1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) =
      X ^ 5 * ((1 - X ^ 2) * (1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) +
        X ^ 13 * ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) + X ^ 16 * (1 - X ^ 2) := by
  have h2 := inv_cancel_one_sub 2 (by norm_num)
  have hQ : ((1 - (X : ℚ⟦X⟧) ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹ *
      ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) = 1 := by
    apply PowerSeries.inv_mul_cancel
    simp [map_sub, map_mul, constantCoeff_X]
  subst hF
  linear_combination (X ^ 13 * ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))) * h2 +
    (X ^ 16 * (1 - X ^ 2)) * hQ


lemma DK_ne_zero : ((1 - (X : ℚ⟦X⟧) ^ 2) * (1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) ≠ 0 := by
  intro h
  have := congrArg (constantCoeff (R := ℚ)) h
  simp [map_sub, map_mul, constantCoeff_X] at this

lemma gf_wu (A : ℚ⟦X⟧) (h : A * ((1 - X ^ 2) * (1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) =
      X ^ 5 * ((1 - X ^ 2) * (1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) +
        X ^ 13 * ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) + X ^ 16 * (1 - X ^ 2)) :
    A * (X ^ 30 - X ^ 23 - X ^ 21 - X ^ 16 + X ^ 14 + X ^ 9 + X ^ 7 - 1) =
      X * (-X ^ 40 - X ^ 38 - X ^ 36 + X ^ 33 - X ^ 32 + 2 * X ^ 31 - X ^ 30 + 2 * X ^ 29 - X ^ 28 +
        X ^ 27 + X ^ 25 - X ^ 24 + 2 * X ^ 23 - X ^ 22 + 2 * X ^ 21 - 2 * X ^ 20 + X ^ 19 - X ^ 16 -
        X ^ 15 - X ^ 14 + X ^ 13 - X ^ 12 + X ^ 11 - X ^ 4) := by
  apply mul_right_cancel₀ DK_ne_zero
  linear_combination (X ^ 30 - X ^ 23 - X ^ 21 - X ^ 16 + X ^ 14 + X ^ 9 + X ^ 7 - 1 : ℚ⟦X⟧) * h

lemma rec_of_wu (b : ℕ → ℕ) (h : (PowerSeries.mk fun n => (b n : ℚ)) *
      (X ^ 30 - X ^ 23 - X ^ 21 - X ^ 16 + X ^ 14 + X ^ 9 + X ^ 7 - 1) =
      X * (-X ^ 40 - X ^ 38 - X ^ 36 + X ^ 33 - X ^ 32 + 2 * X ^ 31 - X ^ 30 + 2 * X ^ 29 - X ^ 28 +
        X ^ 27 + X ^ 25 - X ^ 24 + 2 * X ^ 23 - X ^ 22 + 2 * X ^ 21 - 2 * X ^ 20 + X ^ 19 - X ^ 16 -
        X ^ 15 - X ^ 14 + X ^ 13 - X ^ 12 + X ^ 11 - X ^ 4)) (n : ℕ) (hn : 41 < n) :
    (b n : ℤ) = b (n - 7) + b (n - 9) + b (n - 14) - b (n - 16) - b (n - 21) - b (n - 23) +
        b (n - 30) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := congrArg (coeff (m + 1)) h
  rw [coeff_succ_X_mul] at this
  have hR : coeff m (-X ^ 40 - X ^ 38 - X ^ 36 + X ^ 33 - X ^ 32 + 2 * X ^ 31 - X ^ 30 + 2 * X ^ 29 -
      X ^ 28 + X ^ 27 + X ^ 25 - X ^ 24 + 2 * X ^ 23 - X ^ 22 + 2 * X ^ 21 - 2 * X ^ 20 + X ^ 19 -
      X ^ 16 - X ^ 15 - X ^ 14 + X ^ 13 - X ^ 12 + X ^ 11 - (X : ℚ⟦X⟧) ^ 4) = 0 := by
    simp only [two_mul, map_sub, map_add, map_neg, coeff_X_pow]
    simp (disch := omega) only [if_neg]
    norm_num
  rw [hR] at this
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk] at this
  simp (disch := omega) only [if_pos] at this
  have hq : (b (m + 1) : ℚ) = b (m + 1 - 7) + b (m + 1 - 9) + b (m + 1 - 14) - b (m + 1 - 16) -
      b (m + 1 - 21) - b (m + 1 - 23) + b (m + 1 - 30) := by
    linarith
  exact_mod_cast hq


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a164734.main := by
  intro h1 h2
  have hA : (PowerSeries.mk fun n => (a n : ℚ)) = X ^ 5 + X ^ 13 * (1 - X ^ 2)⁻¹ +
      X ^ 16 * ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹ := by
    ext n
    rw [coeff_mk]
    exact le_antisymm (h2 n) (h1 n)
  have hK := gf_kimura _ hA
  have hW := gf_wu _ hK
  exact ⟨rec_of_wu a hW, hW, hK⟩

end OMA.R_oeis_a164734_R1
