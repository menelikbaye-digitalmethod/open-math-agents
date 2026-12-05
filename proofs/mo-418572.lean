import OMAStatements.S_mo_418572

open Polynomial

theorem oma_torsion_aux {R : Type} [CommRing R] [IsDomain R]
    (I : Ideal R[X]) (h : R[X]) (hI : h ∈ I) (h0 : h ≠ 0)
    (N : Submodule R (R[X] ⧸ I))
    (hN : ∀ i < h.natDegree, Ideal.Quotient.mkₐ R I (X ^ i) ∈ N) :
    ∀ d : ℕ, ∀ p : R[X], p.natDegree = d →
      ∃ k : ℕ, h.leadingCoeff ^ k • Ideal.Quotient.mkₐ R I p ∈ N := by
  have ha : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h0
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hp
  by_cases hp0 : p = 0
  · exact ⟨0, by simp [hp0]⟩
  by_cases hlt : d < h.natDegree
  · refine ⟨0, ?_⟩
    rw [pow_zero, one_smul, p.as_sum_range' h.natDegree (hp ▸ hlt), map_sum]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul]
    exact Submodule.smul_mem _ _ (hN i (Finset.mem_range.mp hi))
  push Not at hlt
  set m := d - h.natDegree
  set P := C h.leadingCoeff * p
  set Q := C p.leadingCoeff * X ^ m * h
  have hQI : Q ∈ I := Ideal.mul_mem_left _ _ hI
  have hmk : h.leadingCoeff • Ideal.Quotient.mkₐ R I p = Ideal.Quotient.mkₐ R I (P - Q) := by
    rw [map_sub, ← map_smul, smul_eq_C_mul]
    have : Ideal.Quotient.mkₐ R I Q = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hQI
    rw [this, sub_zero]
  by_cases hq0 : P - Q = 0
  · exact ⟨1, by rw [pow_one, hmk, hq0, map_zero]; exact N.zero_mem⟩
  have hP0 : P ≠ 0 := mul_ne_zero (by simpa using ha) hp0
  have hPd : P.natDegree = d := by
    simp [P, natDegree_C_mul ha, hp]
  have hQd : Q.natDegree = d := by
    have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
    simp only [Q]
    rw [natDegree_mul (by simp [hc]) h0, natDegree_C_mul_X_pow _ _ hc]
    omega
  have hdeg : (P - Q).degree < P.degree := by
    apply degree_sub_lt_left
    · have hQ0 : Q ≠ 0 := by
        have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
        exact mul_ne_zero (mul_ne_zero (by simpa using hc) (pow_ne_zero _ X_ne_zero)) h0
      rw [degree_eq_natDegree hP0, degree_eq_natDegree hQ0, hPd, hQd]
    · exact hP0
    · simp only [P, Q, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
      ring
  have hlt2 : (P - Q).natDegree < d := hPd ▸ natDegree_lt_natDegree hq0 hdeg
  obtain ⟨k, hk⟩ := ih _ hlt2 (P - Q) rfl
  refine ⟨k + 1, ?_⟩
  rw [pow_succ, mul_smul, hmk]
  exact hk

theorem oma_rank_le {R : Type} [CommRing R] [IsDomain R]
    (I : Ideal R[X]) (h : R[X]) (hI : h ∈ I) (h0 : h ≠ 0) :
    Module.rank R (R[X] ⧸ I) ≤ h.natDegree := by
  set N : Submodule R (R[X] ⧸ I) :=
    Submodule.span R (Set.range fun i : Fin h.natDegree => Ideal.Quotient.mkₐ R I (X ^ (i : ℕ)))
  have hN : ∀ i < h.natDegree, Ideal.Quotient.mkₐ R I (X ^ i) ∈ N :=
    fun i hi => Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hq : Module.rank R ((R[X] ⧸ I) ⧸ N) = 0 := by
    rw [rank_eq_zero_iff]
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I y
    obtain ⟨k, hk⟩ := oma_torsion_aux I h hI h0 N hN _ p rfl
    refine ⟨h.leadingCoeff ^ k, pow_ne_zero _ (leadingCoeff_ne_zero.mpr h0), ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hk
  have hNr : Module.rank R N ≤ h.natDegree := by
    refine (rank_span_le _).trans ?_
    refine Cardinal.mk_range_le.trans ?_
    simp
  rw [← rank_quotient_add_rank_of_isDomain N, hq, zero_add]
  exact hNr

theorem OMA.solution : type_of% @OMA.S_mo_418572.main := by
  intro R _ _ _ I hI hfree
  obtain ⟨h, hhI, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hrk := oma_rank_le I h hhI h0
  have : Module.Finite R (R[X] ⧸ I) :=
    Module.rank_lt_aleph0_iff.mp (hrk.trans_lt (Cardinal.natCast_lt_aleph0))
  set x := Ideal.Quotient.mkₐ R I X
  set f := (Algebra.lmul R (R[X] ⧸ I) x).charpoly with hf
  have hfm : f.Monic := LinearMap.charpoly_monic _
  have hfd : f.natDegree = Module.finrank R (R[X] ⧸ I) := LinearMap.charpoly_natDegree _
  have hmk : ∀ q : R[X], aeval x q = Ideal.Quotient.mkₐ R I q := by
    intro q
    rw [aeval_algHom_apply, aeval_X_left_apply]
  have hfI : f ∈ I := by
    have h1 := LinearMap.aeval_self_charpoly (Algebra.lmul R (R[X] ⧸ I) x)
    rw [← hf, aeval_algHom_apply] at h1
    have h2 := congrArg (fun g => g 1) h1
    simp only [hmk, LinearMap.zero_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h2
    exact h2
  have hrk' : Module.rank R (R[X] ⧸ I) = Module.finrank R (R[X] ⧸ I) :=
    (Module.finrank_eq_rank R _).symm
  refine ⟨f, hfm, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hfI)⟩
  intro p hp
  rw [Ideal.mem_span_singleton, ← modByMonic_eq_zero_iff_dvd hfm]
  by_contra hne
  have hmem : p %ₘ f ∈ I := by
    rw [modByMonic_eq_sub_mul_div p f]
    exact I.sub_mem hp (I.mul_mem_right _ hfI)
  have h3 := oma_rank_le I _ hmem hne
  have h4 : (p %ₘ f).natDegree < f.natDegree :=
    natDegree_lt_natDegree hne (degree_modByMonic_lt p hfm)
  rw [hrk', Nat.cast_le] at h3
  omega
