import OMAStatements.S_oeis_a177185

open OMA.S_oeis_a177185 PowerSeries Finset

noncomputable def A : ℤ⟦X⟧ := mk a
noncomputable def T : ℤ⟦X⟧ := mk fun n => -n-3

lemma hA : A = 1 + C 9*X + X*(A*A) + X^2*T := by
  ext (_|_|n) <;> simp [-eq_intCast, A, a, T, coeff_X_pow_mul', coeff_mul _ (mk a), Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range, sum_add_distrib]
  ring

lemma hT : T - C 2*(X*T) + X^2*T = C 2 * X - C 3 := by
  ext (_|_|n) <;> simp [-eq_intCast, T, coeff_X_pow_mul', coeff_C]
  ring

noncomputable def B : ℤ⟦X⟧ := (1-X-C 2*X*(1-X)*A)
noncomputable def G : ℤ⟦X⟧ := 1-C 6*X-C 27*X^2+C 80*X^3-C 44*X^4

lemma hB : B*B = G := by
  unfold B G
  linear_combination (norm := simp only [map_ofNat] <;> ring1) -4*X*(1-X)^2*hA - 4*X^3*hT

theorem OMA.solution : type_of% @OMA.S_oeis_a177185.main := by
  rintro (_|_|_|_|_|_|m) h
  any_goals omega
  · decide +kernel
  have := congrArg (coeff (m+6)) (show 2*G*d⁄dX ℤ B = d⁄dX ℤ G*B by rw [←hB]; simp; ring)
  simp [←map_ofNat C,-eq_intCast, add_mul,mul_add,sub_mul,mul_sub,mul_assoc,coeff_C_mul,coeff_succ_X_mul,coeff_X_pow_mul',coeff_derivative,coeff_X,Nat.add_assoc,A,B,G] at this ⊢
  ring_nf at this ⊢
  linarith
