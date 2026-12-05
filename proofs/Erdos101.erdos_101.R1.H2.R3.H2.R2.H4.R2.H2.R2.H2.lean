import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R2_H2_R2

open Polynomial in
theorem OMAbz_div (a : ℝ) (f : ℝ[X][X]) (h : f.map (evalRingHom a) = 0) :
    C (X - C a) ∣ f := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  rw [Polynomial.dvd_iff_isRoot]
  have := congrArg (fun g => g.coeff i) h
  simpa [Polynomial.coeff_map] using this

/-- The splitting of two-variable polynomials into iterated one-variable polynomials. -/
noncomputable def OMAbz_phi : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  (MvPolynomial.finSuccEquiv ℝ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv (R := ℝ) (Fin 1)))

theorem OMAbz_compat (v : Fin 2 → ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.eval v P = (OMAbz_phi P).evalEval (v 1) (v 0) := by
  have h : (MvPolynomial.eval v : MvPolynomial (Fin 2) ℝ →+* ℝ) =
      (Polynomial.evalEvalRingHom (v 1) (v 0)).comp (OMAbz_phi : MvPolynomial (Fin 2) ℝ →+* _) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hc : OMAbz_phi (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
        have h0 : (MvPolynomial.C r : MvPolynomial (Fin 2) ℝ) = algebraMap ℝ _ r := rfl
        rw [h0, AlgEquiv.commutes]
        simp [Polynomial.algebraMap_apply]
      simp [hc]
    · intro i
      fin_cases i
      · simp [OMAbz_phi, MvPolynomial.finSuccEquiv_X_zero]
      · have h1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
            MvPolynomial.X (Fin.succ (0 : Fin 1)) := rfl
        simp [OMAbz_phi, h1, MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.uniqueAlgEquiv_apply]
  have := congrArg (fun f => f P) h
  simpa using this


open Polynomial in
theorem OMAbq_det (k D : ℕ) (M : Matrix (Fin k) (Fin k) ℝ[X])
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ k * D := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hprod : (∏ i, M (σ i) i).natDegree ≤ k * D := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ D (fun i _ => h (σ i) i)).trans ?_
    simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hprod
  · rw [hs, Units.neg_smul, one_smul, Polynomial.natDegree_neg]; exact hprod

open Polynomial in
theorem OMAbq_syl (p q : ℝ[X][X]) (m n D : ℕ)
    (hpc : ∀ i, (p.coeff i).natDegree ≤ D) (hqc : ∀ i, (q.coeff i).natDegree ≤ D) :
    ∀ i j, (Polynomial.sylvester p q m n i j).natDegree ≤ D := by
  intro i j
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hqc _
    · simp
  · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hpc _
    · simp

open Polynomial in
theorem OMAbq_base (p q : ℝ[X][X]) (hp : Irreducible p) (hpq : ¬ p ∣ q) (m n D : ℕ)
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hpc : ∀ i, (p.coeff i).natDegree ≤ D) (hqc : ∀ i, (q.coeff i).natDegree ≤ D) :
    ∃ d : ℝ[X], d ≠ 0 ∧ d.natDegree ≤ (m + n + 1) * D ∧
      ∀ a b : ℝ, p.evalEval a b = 0 → q.evalEval a b = 0 → d.eval a = 0 := by
  by_cases hdeg : p.natDegree = 0
  · have hpc0 := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    refine ⟨p.coeff 0, ?_, ?_, ?_⟩
    · intro h0
      rw [h0, map_zero] at hpc0
      exact hp.ne_zero hpc0
    · calc (p.coeff 0).natDegree ≤ D := hpc 0
        _ ≤ (m + n + 1) * D := Nat.le_mul_of_pos_left D (Nat.succ_pos _)
    · intro a b h _
      rw [hpc0, Polynomial.evalEval_C] at h
      exact h
  · obtain ⟨_⟩ := (inferInstance : Nonempty (NormalizedGCDMonoid ℝ[X]))
    have hinj : Function.Injective (algebraMap ℝ[X] (FractionRing ℝ[X])) :=
      IsFractionRing.injective ℝ[X] (FractionRing ℝ[X])
    have hprim : p.IsPrimitive := hp.isPrimitive hdeg
    have hirr : Irreducible (p.map (algebraMap ℝ[X] (FractionRing ℝ[X]))) :=
      (hprim.irreducible_iff_irreducible_map_fraction_map).1 hp
    have hnd : ¬ p.map (algebraMap ℝ[X] (FractionRing ℝ[X])) ∣
        q.map (algebraMap ℝ[X] (FractionRing ℝ[X])) :=
      fun h => hpq (hprim.dvd_of_fraction_map_dvd_fraction_map h)
    have hcop := (hirr.isCoprime_or_dvd _).resolve_right hnd
    have hres := Polynomial.resultant_ne_zero _ _ hcop
    rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.resultant_map_map] at hres
    have hres0 : Polynomial.resultant p q p.natDegree q.natDegree ≠ 0 := by
      intro h0
      exact hres (by rw [h0, map_zero])
    obtain ⟨u, v, _, _, huv⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      (m := p.natDegree) (n := q.natDegree) p q le_rfl le_rfl (Or.inl hdeg)
    refine ⟨Polynomial.resultant p q p.natDegree q.natDegree, hres0, ?_, ?_⟩
    · have h1 := OMAbq_det (p.natDegree + q.natDegree) D
        (Polynomial.sylvester p q p.natDegree q.natDegree)
        (OMAbq_syl p q p.natDegree q.natDegree D hpc hqc)
      calc (Polynomial.resultant p q p.natDegree q.natDegree).natDegree
          ≤ (p.natDegree + q.natDegree) * D := h1
        _ ≤ (m + n + 1) * D := Nat.mul_le_mul_right D (by omega)
    · intro a b h1 h2
      have := congrArg (Polynomial.evalEvalRingHom a b) huv
      simp only [map_add, map_mul, Polynomial.coe_evalEvalRingHom, h1, h2, zero_mul, add_zero,
        Polynomial.evalEval_C] at this
      exact this.symm

open Polynomial in
theorem OMAbq_roots (f : ℝ[X]) (hf : f ≠ 0) (S : Finset ℝ) (hS : ∀ b ∈ S, f.eval b = 0) :
    S.card ≤ f.natDegree := by
  have hsub : S ⊆ f.roots.toFinset := by
    intro b hb
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
    exact hS b hb
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))

open Polynomial in
theorem OMAbq_fiber (p q : ℝ[X][X]) (hp : Irreducible p) (hpq : ¬ p ∣ q) (m n : ℕ)
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) (a : ℝ) (S : Finset ℝ)
    (hS : ∀ b ∈ S, p.evalEval a b = 0 ∧ q.evalEval a b = 0) : S.card ≤ m + n := by
  by_cases h1 : p.map (evalRingHom a) = 0
  · by_cases h2 : q.map (evalRingHom a) = 0
    · exfalso
      obtain ⟨p', hp'⟩ := OMAbz_div a p h1
      obtain ⟨q', hq'⟩ := OMAbz_div a q h2
      have hu : IsUnit p' := by
        rcases hp.isUnit_or_isUnit hp' with h | h
        · exact absurd (Polynomial.isUnit_C.1 h) (Polynomial.not_isUnit_X_sub_C a)
        · exact h
      obtain ⟨w, hw⟩ := hu.dvd (a := q')
      exact hpq ⟨w, by rw [hq', hp', hw]; ring⟩
    · have := OMAbq_roots _ h2 S (fun b hb => by
        rw [Polynomial.map_evalRingHom_eval]; exact (hS b hb).2)
      have h3 : (q.map (evalRingHom a)).natDegree ≤ q.natDegree := Polynomial.natDegree_map_le
      omega
  · have := OMAbq_roots _ h1 S (fun b hb => by
      rw [Polynomial.map_evalRingHom_eval]; exact (hS b hb).1)
    have h3 : (p.map (evalRingHom a)).natDegree ≤ p.natDegree := Polynomial.natDegree_map_le
    omega

open Polynomial in
theorem OMAbq_core (p q : ℝ[X][X]) (hp : Irreducible p) (hpq : ¬ p ∣ q) (m n D : ℕ)
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hpc : ∀ i, (p.coeff i).natDegree ≤ D) (hqc : ∀ i, (q.coeff i).natDegree ≤ D)
    (T : Finset (ℝ × ℝ)) (hT : ∀ z ∈ T, p.evalEval z.1 z.2 = 0 ∧ q.evalEval z.1 z.2 = 0) :
    T.card ≤ (m + n) * ((m + n + 1) * D) := by
  obtain ⟨d, hd, hdD, hroot⟩ := OMAbq_base p q hp hpq m n D hm hn hpc hqc
  have h1 : T.card ≤ (m + n) * (T.image Prod.fst).card := by
    apply Finset.card_le_mul_card_image
    intro a _
    have hinj : Set.InjOn Prod.snd ((T.filter fun z => z.1 = a) : Set (ℝ × ℝ)) := by
      intro z hz w hw hzw
      have hz1 := (Finset.mem_filter.1 hz).2
      have hw1 := (Finset.mem_filter.1 hw).2
      exact Prod.ext (hz1.trans hw1.symm) hzw
    rw [← Finset.card_image_of_injOn hinj]
    apply OMAbq_fiber p q hp hpq m n hm hn a
    intro b hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
    have hz' := Finset.mem_filter.1 hz
    have := hT z hz'.1
    rw [hz'.2] at this
    exact this
  have h2 : (T.image Prod.fst).card ≤ (m + n + 1) * D := by
    refine (OMAbq_roots d hd _ ?_).trans hdD
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
    exact hroot z.1 z.2 (hT z hz).1 (hT z hz).2
  exact h1.trans (Nat.mul_le_mul_left _ h2)

theorem OMAbq_uniq_deg (c : MvPolynomial (Fin 1) ℝ) :
    (MvPolynomial.uniqueAlgEquiv (R := ℝ) (Fin 1) c).natDegree ≤ c.totalDegree := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff c]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [MvPolynomial.uniqueAlgEquiv_monomial]
  refine (Polynomial.natDegree_monomial_le _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp

theorem OMAbq_phi_deg (F : MvPolynomial (Fin 2) ℝ) :
    (OMAbz_phi F).natDegree ≤ F.totalDegree ∧
      ∀ i, ((OMAbz_phi F).coeff i).natDegree ≤ F.totalDegree := by
  have hphi : OMAbz_phi F = Polynomial.map
      (MvPolynomial.uniqueAlgEquiv (R := ℝ) (Fin 1) : MvPolynomial (Fin 1) ℝ →+* Polynomial ℝ)
      (MvPolynomial.finSuccEquiv ℝ 1 F) := rfl
  constructor
  · rw [hphi]
    refine Polynomial.natDegree_map_le.trans ?_
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact MvPolynomial.degreeOf_le_totalDegree F 0
  · intro i
    rw [hphi, Polynomial.coeff_map]
    by_cases h0 : (MvPolynomial.finSuccEquiv ℝ 1 F).coeff i = 0
    · rw [h0]; simp
    · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le F i h0
      exact (OMAbq_uniq_deg _).trans (by omega)

theorem OMAbq_main (d : ℕ) : ∃ k : ℕ, ∀ F P : MvPolynomial (Fin 2) ℝ,
    Irreducible F → 3 ≤ F.totalDegree → F.totalDegree ≤ d → P ≠ 0 → P.totalDegree ≤ 3 →
    ∀ T : Finset (EuclideanSpace ℝ (Fin 2)), k ≤ T.card →
      (∀ p ∈ T, MvPolynomial.eval (fun i => p i) F = 0 ∧ MvPolynomial.eval (fun i => p i) P = 0) →
      F ∣ P := by
  refine ⟨(d + 3) * ((d + 3 + 1) * d) + 1, ?_⟩
  intro F P hF h3 hd _ hP T hk hT
  by_contra hnd
  have hp : Irreducible (OMAbz_phi F) := (MulEquiv.irreducible_iff OMAbz_phi).2 hF
  have hpq : ¬ OMAbz_phi F ∣ OMAbz_phi P := fun h => hnd ((map_dvd_iff OMAbz_phi).1 h)
  have hinj : Function.Injective
      (fun x : EuclideanSpace ℝ (Fin 2) => ((x 1, x 0) : ℝ × ℝ)) := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    ext i
    fin_cases i
    · exact h.2
    · exact h.1
  have hF' := OMAbq_phi_deg F
  have hP' := OMAbq_phi_deg P
  have hcard := OMAbq_core (OMAbz_phi F) (OMAbz_phi P) hp hpq d 3 d
    (hF'.1.trans hd) (hP'.1.trans hP) (fun i => (hF'.2 i).trans hd)
    (fun i => (hP'.2 i).trans (hP.trans (h3.trans hd)))
    (T.image (fun x : EuclideanSpace ℝ (Fin 2) => ((x 1, x 0) : ℝ × ℝ))) (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      have h1 := OMAbz_compat (fun i => x i) F
      have h2 := OMAbz_compat (fun i => x i) P
      exact ⟨h1 ▸ (hT x hx).1, h2 ▸ (hT x hx).2⟩)
  rw [Finset.card_image_of_injective _ hinj] at hcard
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R2_H2_R2.H2 := by
  intro d
  exact OMAbq_main d
