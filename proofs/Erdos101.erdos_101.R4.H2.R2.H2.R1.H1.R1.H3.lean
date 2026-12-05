import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R1

namespace OMA.S101bz

/-- Bezout with a constant right-hand side: an irreducible polynomial over a UFD and a
polynomial it does not divide generate a nonzero constant. -/
theorem bezout_const {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (f g : Polynomial R) (hf : Irreducible f) (hfg : ¬ f ∣ g) :
    ∃ (a b : Polynomial R) (h : R), h ≠ 0 ∧ a * f + b * g = Polynomial.C h := by
  classical
  by_cases hdeg : f.natDegree = 0
  · have hc : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    refine ⟨1, 0, f.coeff 0, ?_, ?_⟩
    · intro h0
      apply hf.ne_zero
      rw [hc, h0, map_zero]
    · rw [one_mul, zero_mul, add_zero]
      exact hc
  · have hprim : f.IsPrimitive := hf.isPrimitive hdeg
    have hirr : Irreducible (f.map (algebraMap R (FractionRing R))) :=
      (hprim.irreducible_iff_irreducible_map_fraction_map).mp hf
    have hndvd : ¬ f.map (algebraMap R (FractionRing R)) ∣
        g.map (algebraMap R (FractionRing R)) :=
      fun hd => hfg (hprim.dvd_of_fraction_map_dvd_fraction_map hd)
    obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).mpr hndvd
    obtain ⟨s, hsm, hs⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
    obtain ⟨t, htm, ht⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hs ht
    refine ⟨Polynomial.C t * IsLocalization.integerNormalization (nonZeroDivisors R) a,
      Polynomial.C s * IsLocalization.integerNormalization (nonZeroDivisors R) b,
      s * t, ?_, ?_⟩
    · exact mul_ne_zero (nonZeroDivisors.ne_zero hsm) (nonZeroDivisors.ne_zero htm)
    · apply Polynomial.map_injective (algebraMap R (FractionRing R))
        (IsFractionRing.injective R (FractionRing R))
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hs, ht]
      rw [map_mul, Polynomial.C_mul]
      linear_combination (Polynomial.C (algebraMap R (FractionRing R) s) *
        Polynomial.C (algebraMap R (FractionRing R) t)) * hab

/-- A nonzero polynomial in one `MvPolynomial` variable is a nonzero univariate polynomial. -/
theorem uni_roots (h : MvPolynomial (Fin 1) ℝ) (hh : h ≠ 0) :
    ∃ q : Polynomial ℝ, q ≠ 0 ∧
      ∀ w : Fin 1 → ℝ, MvPolynomial.eval w h = Polynomial.eval (w 0) q := by
  have hinj : Function.Injective (MvPolynomial.eval (Fin.elim0 : Fin 0 → ℝ)) := by
    intro a b hab
    have ha := MvPolynomial.eq_C_of_isEmpty a
    have hb := MvPolynomial.eq_C_of_isEmpty b
    rw [ha, hb, MvPolynomial.eval_C, MvPolynomial.eval_C] at hab
    rw [ha, hb, hab]
  refine ⟨Polynomial.map (MvPolynomial.eval (Fin.elim0 : Fin 0 → ℝ))
    (MvPolynomial.finSuccEquiv ℝ 0 h), ?_, ?_⟩
  · intro h0
    apply hh
    have h1 := Polynomial.map_injective _ hinj (h0.trans (Polynomial.map_zero _).symm)
    exact (MvPolynomial.finSuccEquiv ℝ 0).injective (h1.trans (map_zero _).symm)
  · intro w
    have hw : w = Fin.cons (w 0) (Fin.elim0 : Fin 0 → ℝ) := by
      funext i
      fin_cases i
      rfl
    rw [← MvPolynomial.eval_eq_eval_mv_eval', ← hw]

/-- The second coordinate of a common zero is a root of a fixed nonzero polynomial. -/
theorem coord_one (F G : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F) (hFG : ¬ F ∣ G) :
    ∃ q : Polynomial ℝ, q ≠ 0 ∧ ∀ v : Fin 2 → ℝ,
      MvPolynomial.eval v F = 0 → MvPolynomial.eval v G = 0 → Polynomial.eval (v 1) q = 0 := by
  have hf : Irreducible (MvPolynomial.finSuccEquiv ℝ 1 F) :=
    (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℝ 1)).mpr hF
  have hfg : ¬ MvPolynomial.finSuccEquiv ℝ 1 F ∣ MvPolynomial.finSuccEquiv ℝ 1 G :=
    fun hd => hFG ((map_dvd_iff (MvPolynomial.finSuccEquiv ℝ 1)).mp hd)
  obtain ⟨a, b, h, hh, hab⟩ := bezout_const _ _ hf hfg
  obtain ⟨q, hq, hqe⟩ := uni_roots h hh
  refine ⟨q, hq, ?_⟩
  intro v hvF hvG
  have hvF' : Polynomial.eval (v 0) (Polynomial.map (MvPolynomial.eval (Fin.tail v))
      (MvPolynomial.finSuccEquiv ℝ 1 F)) = 0 := by
    rw [← MvPolynomial.eval_eq_eval_mv_eval', Fin.cons_self_tail]
    exact hvF
  have hvG' : Polynomial.eval (v 0) (Polynomial.map (MvPolynomial.eval (Fin.tail v))
      (MvPolynomial.finSuccEquiv ℝ 1 G)) = 0 := by
    rw [← MvPolynomial.eval_eq_eval_mv_eval', Fin.cons_self_tail]
    exact hvG
  have key := congrArg (fun P => Polynomial.eval (v 0)
    (Polynomial.map (MvPolynomial.eval (Fin.tail v)) P)) hab
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.map_C, Polynomial.eval_C] at key
  rw [hvF', hvG', mul_zero, mul_zero, add_zero] at key
  have h2 := hqe (Fin.tail v)
  rw [← key] at h2
  exact h2.symm

/-- The first coordinate of a common zero is a root of a fixed nonzero polynomial. -/
theorem coord_zero (F G : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F) (hFG : ¬ F ∣ G) :
    ∃ q : Polynomial ℝ, q ≠ 0 ∧ ∀ v : Fin 2 → ℝ,
      MvPolynomial.eval v F = 0 → MvPolynomial.eval v G = 0 → Polynomial.eval (v 0) q = 0 := by
  have hf : Irreducible (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) F) :=
    (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1))).mpr hF
  have hfg : ¬ MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) F ∣
      MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) G :=
    fun hd => hFG ((map_dvd_iff (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1))).mp hd)
  obtain ⟨q, hq, hqe⟩ := coord_one _ _ hf hfg
  refine ⟨q, hq, ?_⟩
  intro v hvF hvG
  have hcomp : (v ∘ Equiv.swap (0 : Fin 2) 1) ∘ Equiv.swap (0 : Fin 2) 1 = v := by
    funext i
    simp
  have h1 := hqe (v ∘ Equiv.swap (0 : Fin 2) 1)
    (by rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename, hcomp]; exact hvF)
    (by rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename, hcomp]; exact hvG)
  simpa using h1

end OMA.S101bz

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R1.H3 := by
  intro F G hF hG hdeg
  have hFG : ¬ F ∣ G := fun hd =>
    absurd (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hd hG) (not_le.mpr hdeg)
  obtain ⟨q0, hq0, h0⟩ := OMA.S101bz.coord_zero F G hF hFG
  obtain ⟨q1, hq1, h1⟩ := OMA.S101bz.coord_one F G hF hFG
  have hfin : ({p : EuclideanSpace ℝ (Fin 2) | q0.IsRoot (p 0) ∧ q1.IsRoot (p 1)}).Finite := by
    have hprod := (Polynomial.finite_setOfPred_isRoot hq0).prod
      (Polynomial.finite_setOfPred_isRoot hq1)
    refine (hprod.preimage (f := fun p : EuclideanSpace ℝ (Fin 2) => (p 0, p 1)) ?_).subset ?_
    · intro p _ p' _ hpp
      ext i
      fin_cases i
      · exact congrArg Prod.fst hpp
      · exact congrArg Prod.snd hpp
    · intro p hp
      exact hp
  refine hfin.subset ?_
  intro p hp
  exact ⟨h0 (fun i => p i) hp.1 hp.2, h1 (fun i => p i) hp.1 hp.2⟩
