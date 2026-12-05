import OMAStatements.S_oeis_a177183

open OMA.S_oeis_a177183 PowerSeries

noncomputable def A : ℤ⟦X⟧ := mk a
noncomputable def T : ℤ⟦X⟧ := mk fun n => -n-3

theorem hA : A = 1 + C 7*X + X*(A*A) + X^2*T := by
  ext (_|_|n) <;> simp [-eq_intCast, A, a, T, coeff_X_pow_mul', coeff_mul _ (mk a), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range, Finset.sum_add_distrib]
  ring

theorem hT : T - C 2*(X*T) + X^2*T = C 2 * X - C 3 := by
  ext (_|_|n) <;> simp [-eq_intCast, T, coeff_X_pow_mul', coeff_C] <;> ring

theorem hB : (1 - X - C 2*X*(1-X)*A)^2 = 1 - C 6*X - C 19*X^2 + C 64*X^3 - C 36*X^4 := by
  linear_combination (norm := simp only [map_ofNat] <;> ring1) (-4*X*(1-X)^2) * hA - 4*X^3*hT

theorem hO : C 4 * ((X + C (-7)*X^2 + C (-13)*X^3 + C 83*X^4 + C (-100)*X^5 + C 36*X^6) * d⁄dX ℤ A + (1 + C (-5)*X + C 9*X^2 + C (-13)*X^3 + C 4*X^4) * A - (1 + C 11*X + C (-48)*X^2 + C 52*X^3 + C (-18)*X^4)) = 0 := by
  have h := congrArg (d⁄dX ℤ) hB
  simp [-eq_intCast, Derivation.leibniz] at h
  linear_combination (norm := simp only [map_ofNat, map_neg] <;> ring1) 2*(-1 - 2*(1-2*X)*A - 2*X*(1-X)*d⁄dX ℤ A)*hB - (1 - X - 2*X*(1-X)*A)*h

theorem OMA.solution : type_of% @OMA.S_oeis_a177183.main := by
  rintro (_|_|_|_|_|_|m) h
  any_goals omega
  · decide +kernel
  have := congrArg (coeff (m+6)) hO
  simp [-eq_intCast, mul_add, add_mul, mul_sub, mul_assoc, coeff_X_pow_mul', coeff_derivative, A] at this
  push_cast
  linarith
