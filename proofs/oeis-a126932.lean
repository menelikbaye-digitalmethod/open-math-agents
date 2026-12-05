import OMAStatements.S_oeis_a126932

namespace OMA.S_oeis_a126932

open PowerSeries

private theorem binomial_half_sq :
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = (1 : PowerSeries ℚ) + X := by
  rw [pow_two, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num, binomialSeries_nat, pow_one]

private theorem root_sq :
    root ^ 2 = (1 + X) * (1 - C 3 * X) := by
  rw [root, mul_pow, ← map_pow, binomial_half_sq, map_add, map_one, rescale_X, map_neg]
  ring

private theorem root_derivative :
    (1 + X) * (1 - C 3 * X) * derivative ℚ root + (1 + C 3 * X) * root = 0 := by
  have h : 2 * root * derivative ℚ root = -2 * (1 + C 3 * X) := by
    calc
      _ = derivative ℚ (root ^ 2) := by rw [derivative_pow]; norm_num
      _ = _ := by
        rw [root_sq]
        simp [Derivation.leibniz, smul_eq_mul]
        simp only [map_ofNat]
        ring
  have htwo : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    norm_num only [map_ofNat, map_zero] at hc
  refine (mul_eq_zero.mp (show (2 : PowerSeries ℚ) * _ = 0 from ?_)).resolve_left htwo
  linear_combination root * h - 2 * derivative ℚ root * root_sq

private theorem defining_relation :
    C 2 * (C 2 - C 13 * X + C 21 * X ^ 2) * generatingFunction =
      root + C 3 * (1 - C 3 * X) := by
  have h : constantCoeff (C 2 * (C 2 - C 13 * X + C 21 * X ^ 2) : PowerSeries ℚ) ≠ 0 := by
    norm_num
  rw [generatingFunction, mul_left_comm, PowerSeries.mul_inv_cancel _ h, mul_one]

private theorem differential_equation :
    (C 2 - C 11 * X + C 8 * X ^ 2 + C 21 * X ^ 3) * derivative ℚ generatingFunction
      + (C 21 * X ^ 2 + C 28 * X - C 11) * generatingFunction + C 3 = 0 := by
  let R : PowerSeries ℚ := 1 - C 3 * X
  have hR : (C 2 * R : PowerSeries ℚ) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    norm_num [R] at hc
  refine (mul_eq_zero.mp (show C 2 * R * _ = 0 from ?_)).resolve_left hR
  have h := congrArg (derivative ℚ) defining_relation
  simp [Derivation.leibniz, smul_eq_mul, pow_two] at h
  dsimp only [R]
  have hd := defining_relation
  have hr := root_derivative
  simp only [map_ofNat] at h hd hr ⊢
  linear_combination (1 - 3 * X) * (1 + X) * h + (1 + 3 * X) * hd + hr

private theorem coeff_X_mul_shift (f : PowerSeries ℚ) (k : ℕ) :
    coeff k (X * f) = if 1 ≤ k then coeff (k - 1) f else 0 := by
  simpa only [pow_one] using coeff_X_pow_mul' f 1 k

/-- The complete recurrence conjectured by R. J. Mathar in the source entry. -/
theorem recurrence : ∀ n : ℕ, 3 ≤ n →
    2 * (n : ℚ) * a n - 11 * (n : ℚ) * a (n - 1) +
      4 * (2 * (n : ℚ) + 3) * a (n - 2) +
      21 * ((n : ℚ) - 2) * a (n - 3) = 0 := by
  intro n hn
  have h := congrArg (coeff (n - 1)) differential_equation
  simp only [add_mul, sub_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
    coeff_X_mul_shift, coeff_X_pow_mul', coeff_derivative, map_zero, coeff_C,
    show n - 1 ≠ 0 by omega, if_false] at h
  by_cases h3 : n = 3
  · subst n
    norm_num [a, coeff_X_pow_mul', coeff_succ_X_mul, coeff_derivative] at h ⊢
    linear_combination h
  · have h4 : 4 ≤ n := by omega
    simp only [show 1 ≤ n - 1 by omega, show 2 ≤ n - 1 by omega, show 3 ≤ n - 1 by omega,
      if_true, show n - 1 + 1 = n by omega, show n - 2 + 1 = n - 1 by omega,
      show n - 3 + 1 = n - 2 by omega, show n - 4 + 1 = n - 3 by omega,
      show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
      show n - 1 - 3 = n - 4 by omega] at h
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega)] at h
    unfold a
    linear_combination h

end OMA.S_oeis_a126932


theorem OMA.solution : type_of% @OMA.S_oeis_a126932.main :=
  OMA.S_oeis_a126932.recurrence
