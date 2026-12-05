import OMAStatements.S_mo_471748

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_471748.main := by
  intro a ha P hprim hlc hmin
  classical
  set Q : ℂ[X] := P.map (Int.castRingHom ℂ) with hQ
  have hP0 : P ≠ 0 := by
    rintro rfl; simp at hlc
  have hQ0 : Q ≠ 0 := by
    rw [hQ]; exact (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hP0
  have hQdeg : Q.natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) P
  have hlcQ : Q.leadingCoeff = (P.leadingCoeff : ℂ) := by
    rw [hQ, leadingCoeff_map_of_injective (RingHom.injective_int _)]; simp
  have hlcq : (P.leadingCoeff : ℚ) ≠ 0 := by exact_mod_cast hlc.ne'
  have hPdeg : P.natDegree = (minpoly ℚ a).natDegree := by
    have := congrArg natDegree hmin
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_C_mul hlcq] at this
    exact this
  -- Q is lc • (minpoly ℚ a) mapped to ℂ
  have hQmin : Q = C (P.leadingCoeff : ℂ) * (minpoly ℚ a).map (algebraMap ℚ ℂ) := by
    have h1 : Q = (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      rw [hQ, Polynomial.map_map]; congr 1
    rw [h1, hmin, Polynomial.map_mul, map_C]; simp
  -- height bound on supNorm
  have hsup : Q.supNorm ≤ (OMA.S_mo_471748.height P : ℝ) := by
    obtain ⟨i, hi⟩ := Q.exists_eq_supNorm
    rw [hi, hQ, coeff_map]
    simp only [eq_intCast, Complex.norm_intCast]
    by_cases hik : i ≤ P.natDegree
    · have : (P.coeff i).natAbs ≤ OMA.S_mo_471748.height P :=
        Finset.le_sup (f := fun k => (P.coeff k).natAbs) (Finset.mem_range.2 (by omega))
      have h2 : ((P.coeff i).natAbs : ℝ) ≤ OMA.S_mo_471748.height P := by exact_mod_cast this
      rw [Nat.cast_natAbs, Int.cast_abs] at h2
      exact h2
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hM : Q.mahlerMeasure ≤ Real.sqrt ((minpoly ℚ a).natDegree + 1) *
      (OMA.S_mo_471748.height P : ℝ) := by
    refine (Q.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm).trans ?_
    rw [hQdeg, hPdeg]
    gcongr
  have hlc1 : (1 : ℝ) ≤ ‖Q.leadingCoeff‖ := by
    rw [hlcQ, Complex.norm_intCast]
    have : (1 : ℤ) ≤ P.leadingCoeff := hlc
    have : (1 : ℝ) ≤ (P.leadingCoeff : ℝ) := by exact_mod_cast this
    exact this.trans (le_abs_self _)
  have hRHS : 0 ≤ Real.sqrt ((minpoly ℚ a).natDegree + 1) * (OMA.S_mo_471748.height P : ℝ) := by
    positivity
  unfold OMA.S_mo_471748.size
  refine max_le ?_ ?_
  · -- house
    unfold OMA.S_mo_471748.house
    refine Real.sSup_le ?_ hRHS
    rintro _ ⟨z, hz, rfl⟩
    have hmz : aeval z (minpoly ℚ a) = 0 := (mem_rootSet.1 hz).2
    have hzQ : z ∈ Q.roots := by
      rw [mem_roots hQ0, IsRoot, hQmin, eval_mul, eval_C, eval_map_algebraMap, hmz, mul_zero]
    refine le_trans ?_ ((prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff hlc1).trans hM)
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hzQ
    rw [ht, Multiset.map_cons, Multiset.prod_cons]
    have h1 : 1 ≤ (t.map (fun a ↦ max 1 ‖a‖)).prod :=
      Multiset.one_le_prod (by simp)
    calc ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
      _ = max 1 ‖z‖ * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr
  · -- denominator
    have haP : aeval a P = 0 := by
      have : aeval a (P.map (Int.castRingHom ℚ)) = 0 := by
        rw [hmin, aeval_mul, minpoly.aeval, mul_zero]
      rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap] at this
      exact this
    have hint := isIntegral_leadingCoeff_smul P a haP
    have hden : OMA.S_mo_471748.den a ≤ P.leadingCoeff.toNat := by
      apply Nat.sInf_le
      refine ⟨by omega, ?_⟩
      have e : ((P.leadingCoeff.toNat : ℕ) : ℂ) * a = P.leadingCoeff • a := by
        rw [zsmul_eq_mul]; congr 1
        rw [show ((P.leadingCoeff.toNat : ℕ) : ℂ) = ((P.leadingCoeff.toNat : ℤ) : ℂ) by norm_cast,
          Int.toNat_of_nonneg hlc.le]
      rw [e]; exact hint
    have hlcH : P.leadingCoeff.toNat ≤ OMA.S_mo_471748.height P := by
      have : (P.coeff P.natDegree).natAbs ≤ OMA.S_mo_471748.height P :=
        Finset.le_sup (f := fun k => (P.coeff k).natAbs) (Finset.mem_range.2 (by omega))
      have e : P.leadingCoeff.toNat = (P.coeff P.natDegree).natAbs := by
        rw [← leadingCoeff]; omega
      omega
    have h1 : (OMA.S_mo_471748.den a : ℝ) ≤ OMA.S_mo_471748.height P := by
      exact_mod_cast hden.trans hlcH
    have hs : (1 : ℝ) ≤ Real.sqrt ((minpoly ℚ a).natDegree + 1) := by
      rw [Real.one_le_sqrt]; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ (minpoly ℚ a).natDegree)]
    calc (OMA.S_mo_471748.den a : ℝ) ≤ 1 * OMA.S_mo_471748.height P := by simpa using h1
      _ ≤ _ := by gcongr
