import OMAStatements.S_oeis_a219276

-- The original Lean proof and Eisenstein argument are by @sobrien032.

open Polynomial OMA.S_oeis_a219276

private theorem t4_formula : t4 = C 8 * X ^ 4 - C 8 * X ^ 2 + C 1 := by
  rw [t4, show (4 : ℤ) = 2 * 2 by decide, Chebyshev.T_mul, Chebyshev.T_two]
  simp [sub_comp, mul_comp, pow_comp]
  ring

private noncomputable def eisensteinQuartic : ℤ[X] :=
  X ^ 4 - C 4 * X ^ 2 + C 2

private theorem eisensteinQuartic_monic : eisensteinQuartic.Monic := by
  unfold eisensteinQuartic
  monicity!

private theorem eisensteinQuartic_irreducible : Irreducible eisensteinQuartic := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
    Int.prime_two
  have hDegree : eisensteinQuartic.degree = (4 : ℕ) := by
    unfold eisensteinQuartic
    compute_degree!
  apply irreducible_of_eisenstein_criterion hP _ _ _ _ eisensteinQuartic_monic.isPrimitive
  · rw [eisensteinQuartic_monic.leadingCoeff]
    intro h
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h isUnit_one)
  · intro n hn
    rw [hDegree] at hn
    have hn' : n < 4 := by exact_mod_cast hn
    interval_cases n <;>
      norm_num [P, Ideal.mem_span_singleton, eisensteinQuartic, coeff_add, coeff_sub,
        coeff_C_mul, coeff_X_pow]
  · rw [hDegree]
    norm_num
  · norm_num [P, Ideal.span_singleton_pow, Ideal.mem_span_singleton, eisensteinQuartic,
      coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow]

private theorem t4_irreducible : Irreducible (t4.map (Int.castRingHom ℚ)) := by
  let e := algEquivCMulXAddC (2 : ℚ) 0
  have hg : Irreducible (eisensteinQuartic.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      eisensteinQuartic_monic.isPrimitive).mp eisensteinQuartic_irreducible
  have he : Irreducible (e (eisensteinQuartic.map (Int.castRingHom ℚ))) :=
    (MulEquiv.irreducible_iff e).mpr hg
  have hIdentity : e (eisensteinQuartic.map (Int.castRingHom ℚ)) =
      C 2 * t4.map (Int.castRingHom ℚ) := by
    simp [e, algEquivCMulXAddC_apply, ← comp_eq_aeval, eisensteinQuartic, t4_formula,
      add_comp, sub_comp, mul_comp, pow_comp, C_ofNat]
    ring
  rw [hIdentity] at he
  exact (irreducible_isUnit_mul (isUnit_C.mpr (by norm_num : IsUnit (2 : ℚ)))).mp he

theorem OMA.solution : type_of% @OMA.S_oeis_a219276.main := by
  intro bunyakovsky
  refine bunyakovsky t4 (by norm_num [t4]) (by norm_num [t4]) t4_irreducible ?_
  intro d hd
  -- T₄(1) = 1 rules out every fixed divisor d > 1.
  refine ⟨1, by decide, ?_⟩
  simp only [Nat.cast_one, t4, Chebyshev.T_eval_one]
  exact fun h => hd.not_ge (Int.le_of_dvd (by decide) h)
