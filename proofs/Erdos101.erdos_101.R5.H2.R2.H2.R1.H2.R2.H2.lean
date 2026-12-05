import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R1_H2_R2

open Polynomial in
theorem OMAbz_bezout {A : Type} [CommRing A] [IsDomain A] [NormalizedGCDMonoid A]
    (p q : A[X]) (hp : Irreducible p) (hdeg : p.natDegree ≠ 0) (hpq : ¬ p ∣ q) :
    ∃ d : A, d ≠ 0 ∧ ∃ u v : A[X], u * p + v * q = C d := by
  have hprim : p.IsPrimitive := hp.isPrimitive hdeg
  have hirr : Irreducible (p.map (algebraMap A (FractionRing A))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).1 hp
  have hnd : ¬ p.map (algebraMap A (FractionRing A)) ∣ q.map (algebraMap A (FractionRing A)) :=
    fun h => hpq (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  obtain ⟨u, v, huv⟩ := (hirr.isCoprime_or_dvd _).resolve_right hnd
  obtain ⟨b1, hb1, h1⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) u
  obtain ⟨b2, hb2, h2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) v
  refine ⟨b1 * b2, mul_ne_zero (nonZeroDivisors.ne_zero hb1) (nonZeroDivisors.ne_zero hb2),
    C b2 * IsLocalization.integerNormalization (nonZeroDivisors A) u,
    C b1 * IsLocalization.integerNormalization (nonZeroDivisors A) v, ?_⟩
  apply Polynomial.map_injective (algebraMap A (FractionRing A))
    (IsFractionRing.injective A (FractionRing A))
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, h1, h2]
  rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply]
  have : C ((algebraMap A (FractionRing A)) b2) * (C ((algebraMap A (FractionRing A)) b1) * u) *
        Polynomial.map (algebraMap A (FractionRing A)) p +
      C ((algebraMap A (FractionRing A)) b1) * (C ((algebraMap A (FractionRing A)) b2) * v) *
        Polynomial.map (algebraMap A (FractionRing A)) q =
      C ((algebraMap A (FractionRing A)) b1) * C ((algebraMap A (FractionRing A)) b2) *
        (u * Polynomial.map (algebraMap A (FractionRing A)) p +
          v * Polynomial.map (algebraMap A (FractionRing A)) q) := by ring
  rw [this, huv, mul_one, ← C_mul, ← map_mul]

open Polynomial in
theorem OMAbz_div (a : ℝ) (f : ℝ[X][X]) (h : f.map (evalRingHom a) = 0) :
    C (X - C a) ∣ f := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  rw [Polynomial.dvd_iff_isRoot]
  have := congrArg (fun g => g.coeff i) h
  simpa [Polynomial.coeff_map] using this

open Polynomial in
theorem OMAbz_fiber (p q : ℝ[X][X]) (hp : Irreducible p) (hpq : ¬ p ∣ q) (a : ℝ) :
    {b : ℝ | p.evalEval a b = 0 ∧ q.evalEval a b = 0}.Finite := by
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
    · refine (Polynomial.finite_setOfPred_isRoot h2).subset ?_
      intro b hb
      have := hb.2
      rw [← Polynomial.map_evalRingHom_eval] at this
      exact this
  · refine (Polynomial.finite_setOfPred_isRoot h1).subset ?_
    intro b hb
    have := hb.1
    rw [← Polynomial.map_evalRingHom_eval] at this
    exact this

open Polynomial in
theorem OMAbz_base (p q : ℝ[X][X]) (hp : Irreducible p) (hpq : ¬ p ∣ q) :
    ∃ d : ℝ[X], d ≠ 0 ∧ ∀ a b : ℝ, p.evalEval a b = 0 → q.evalEval a b = 0 → d.eval a = 0 := by
  by_cases hdeg : p.natDegree = 0
  · have hpc := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    refine ⟨p.coeff 0, ?_, ?_⟩
    · intro h0
      rw [h0, map_zero] at hpc
      exact hp.ne_zero hpc
    · intro a b h _
      rw [hpc, Polynomial.evalEval_C] at h
      exact h
  · obtain ⟨_⟩ := (inferInstance : Nonempty (NormalizedGCDMonoid ℝ[X]))
    obtain ⟨d, hd, u, v, huv⟩ := OMAbz_bezout p q hp hdeg hpq
    refine ⟨d, hd, ?_⟩
    intro a b h1 h2
    have := congrArg (Polynomial.evalEvalRingHom a b) huv
    simp only [map_add, map_mul, Polynomial.coe_evalEvalRingHom, h1, h2, mul_zero, add_zero,
      Polynomial.evalEval_C] at this
    exact this.symm

open Polynomial in
theorem OMAbz_core (p q : ℝ[X][X]) (hp : Irreducible p) (hpq : ¬ p ∣ q) :
    {z : ℝ × ℝ | p.evalEval z.1 z.2 = 0 ∧ q.evalEval z.1 z.2 = 0}.Finite := by
  obtain ⟨d, hd, hroot⟩ := OMAbz_base p q hp hpq
  have hfin : (⋃ a ∈ {a : ℝ | d.IsRoot a},
      (Prod.mk a) '' {b : ℝ | p.evalEval a b = 0 ∧ q.evalEval a b = 0}).Finite :=
    Set.Finite.biUnion (Polynomial.finite_setOfPred_isRoot hd)
      (fun a _ => (OMAbz_fiber p q hp hpq a).image _)
  refine hfin.subset ?_
  rintro ⟨a, b⟩ ⟨h1, h2⟩
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, exists_prop]
  exact ⟨a, hroot a b h1 h2, b, ⟨h1, h2⟩, rfl⟩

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

theorem OMAbz_main (P Q : MvPolynomial (Fin 2) ℝ) (hP : Irreducible P)
    (hinf : Set.Infinite {x : EuclideanSpace ℝ (Fin 2) |
      MvPolynomial.eval (fun i => x i) P = 0 ∧ MvPolynomial.eval (fun i => x i) Q = 0}) :
    P ∣ Q := by
  by_contra hnd
  have hp : Irreducible (OMAbz_phi P) := (MulEquiv.irreducible_iff OMAbz_phi).2 hP
  have hpq : ¬ OMAbz_phi P ∣ OMAbz_phi Q := fun h => hnd ((map_dvd_iff OMAbz_phi).1 h)
  have hfin := OMAbz_core (OMAbz_phi P) (OMAbz_phi Q) hp hpq
  apply hinf
  have hinj : Function.Injective
      (fun x : EuclideanSpace ℝ (Fin 2) => ((x 1, x 0) : ℝ × ℝ)) := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    ext i
    fin_cases i
    · exact h.2
    · exact h.1
  refine (hfin.preimage hinj.injOn).subset ?_
  intro x hx
  have h1 := OMAbz_compat (fun i => x i) P
  have h2 := OMAbz_compat (fun i => x i) Q
  simp only [Set.mem_preimage]
  exact ⟨h1 ▸ hx.1, h2 ▸ hx.2⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1_H2_R2.H2 := by
  intro P Q hP hinf
  exact OMAbz_main P Q hP hinf
