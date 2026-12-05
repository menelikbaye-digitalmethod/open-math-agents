import OMAStatements.S_mo_332670

open OMA.S_mo_332670

private lemma dc (v : LaurentPolynomial ℂ) (k : ℤ) : (dagger v).coeff k = star (v.coeff (-k)) := by
  simp [dagger, AddMonoidAlgebra.coe_mapRingHom]

theorem OMA.solution : type_of% @OMA.S_mo_332670.main := by
  classical
  let u : LaurentPolynomial ℂ := 1 - LaurentPolynomial.T 1
  have dne {v : LaurentPolynomial ℂ} (hv : v ≠ 0) : dagger v ≠ 0 := fun h => hv <| by
    ext k; simpa [dc] using congrArg (fun p : LaurentPolynomial ℂ => p.coeff (-k)) h
  have hu : u ≠ 0 := fun h => by
    have h1 : (1 : LaurentPolynomial ℂ).coeff 1 = 0 := by rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]; norm_num
    have := congrArg (fun p : LaurentPolynomial ℂ => p.coeff 1) h
    simp [u, h1] at this
  refine ⟨dagger u * u, mul_ne_zero (dne hu) hu, fun v => ?_, fun b hb hp => ?_⟩
  · rw [show dagger v * (dagger u * u) * v = dagger (u * v) * (u * v) by simp only [dagger, map_mul]; ring,
      AddMonoidAlgebra.coeff_mul_apply_right]
    simp only [Finsupp.sum, Complex.re_sum, zero_add, dc, neg_neg]
    exact Finset.sum_nonneg fun k _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj]; simpa using Complex.normSq_nonneg _
  · let aug : LaurentPolynomial ℂ →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ ℤ 1
    have hau : aug u = 0 := by
      simp only [aug, u, map_sub, map_one, LaurentPolynomial.T, AddMonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, one_mul, sub_self]
    have hne : dagger b * (dagger u * u) * b ≠ 0 := mul_ne_zero (mul_ne_zero (dne hb) (mul_ne_zero (dne hu) hu)) hb
    have hpos : 0 < (aug (dagger b * (dagger u * u) * b)).re := by
      rw [AddMonoidAlgebra.lift_apply']
      simp only [MonoidHom.one_apply, mul_one, Algebra.algebraMap_self_apply, Finsupp.sum, Complex.re_sum]
      exact Finset.sum_pos (fun k hk => (hp k hk).1) (Finsupp.support_nonempty_iff.2 fun hz => hne (by ext; simp [hz]))
    simp [hau] at hpos
