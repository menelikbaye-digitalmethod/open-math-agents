import OMAStatements.S_oeis_a177168

/-! The quadratic convolution makes the generating function `F` algebraic: with `S = 1 - 2 X F`,
`(1 - X) S^2 = 1 - 5 X - 16 X^2 + 28 X^3`. Differentiating and eliminating `S^2` gives a first
order linear equation for `S` (`S` is not a zero divisor), hence one for `F` with polynomial
coefficients; the recurrence is its coefficient of `X^(m+4)`. -/

open PowerSeries OMA.S_oeis_a177168

theorem cv (k : ℕ) : a (k + 2) - ∑ j ∈ Finset.range (k + 2), a j * a (k + 1 - j) = -2 := by
  rw [a]
  simp [Fin.sum_univ_eq_sum_range (fun j => a j * a (k + 1 - j))]

theorem OMA.solution : type_of% @OMA.S_oeis_a177168.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : derivative ℤ (OfNat.ofNat k : ℤ⟦X⟧) = 0 :=
    Derivation.map_natCast _ k
  set F : ℤ⟦X⟧ := mk a with hF
  set B : ℤ⟦X⟧ := mk fun n => a (n + 1) - ∑ j ∈ Finset.range (n + 1), a j * a (n - j) with hB
  have e1 : F = 1 + X * (F * F + B) := by
    ext (_ | n)
    · simp [hF, a]
    · rw [map_add, coeff_succ_X_mul, map_add, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [hF, hB]
  have e2 : (1 - X) * B = 5 - 7 * X := by
    simp only [← map_ofNat (C (R := ℤ))]
    ext (_ | _ | n)
    · simp [sub_mul, hB, a, -eq_intCast]
    · simp [sub_mul, coeff_succ_X_mul, hB, a, Finset.sum_range_succ, -eq_intCast]
    · simp [sub_mul, coeff_succ_X_mul, hB, cv, -eq_intCast]
  have hs : (1 - X) * (1 - 2 * X * F) ^ 2 = 1 - 5 * X - 16 * X ^ 2 + 28 * X ^ 3 := by
    linear_combination (-4 * X) * ((1 - X) * e1 + X * e2)
  have f (i : ℕ) : coeff i F = a i := by simp [hF]
  have t (i : ℕ) : coeff i (X * derivative ℤ F) = i * a i := by
    cases i <;> simp [coeff_derivative, hF, mul_comm]
  generalize hS : (1 - 2 * X * F : ℤ⟦X⟧) = S at hs
  have dS : derivative ℤ S = -2 * F - 2 * (X * derivative ℤ F) := by
    rw [← hS]
    simp [Derivation.leibniz, z]
    ring
  have hd := congrArg (derivative ℤ) hs
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at hd
  have E : 2 * (1 - X) * (1 - 5 * X - 16 * X ^ 2 + 28 * X ^ 3) * derivative ℤ S
      - ((1 - X) * (-5 - 32 * X + 84 * X ^ 2) + (1 - 5 * X - 16 * X ^ 2 + 28 * X ^ 3)) * S = 0 :=
    (mul_eq_zero.1 (by
      linear_combination (1 - 5 * X - 16 * X ^ 2 + 28 * X ^ 3) * hd - (-5 - 32 * X + 84 * X ^ 2) * hs : S * _ = 0)).resolve_left
      (by rw [← hS]; exact fun e => by simpa using congrArg constantCoeff e)
  rw [dS, ← hS] at E
  simp only [← map_ofNat (C (R := ℤ))] at E
  have c := congrArg (coeff (m + 4)) E
  simp [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, t, f, coeff_X, -eq_intCast] at c ⊢
  linarith
