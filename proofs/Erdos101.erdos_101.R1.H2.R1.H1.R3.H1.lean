import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.UniqueFactorization

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R3.H1 (weak Bézout)
-- Credit: @Salofe

/-!
Write a plane polynomial as a polynomial in the first coordinate over `ℝ[y]`. An
irreducible polynomial is primitive there (or constant in the first coordinate), so by
Gauss's lemma it stays irreducible over the fraction field and is coprime to any
polynomial that it does not divide. The resultant is then a nonzero element of `ℝ[y]`
that vanishes at every common ordinate, so the ordinates are finite. Swapping the two
coordinates bounds the abscissas as well.
-/

open EuclideanGeometry MvPolynomial

namespace OMA.Helpers

/-- Evaluation at a point of the plane through the presentation as a polynomial in the
first coordinate with coefficients in the second. -/
lemma e101_eval_split (f : MvPolynomial (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v f =
      MvPolynomial.eval (fun _ : Fin 1 => v 1)
        (Polynomial.eval (MvPolynomial.C (v 0)) (finSuccEquiv ℝ 1 f)) := by
  rw [eval_polynomial_eval_finSuccEquiv]
  have hv : (Fin.cases (MvPolynomial.eval (fun _ : Fin 1 => v 1) (MvPolynomial.C (v 0)))
      (fun _ : Fin 1 => v 1) : Fin 2 → ℝ) = v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · fin_cases j
      rfl
  rw [hv]

/-- The Bezout identity with a nonzero constant for an irreducible polynomial over the
coefficient ring `ℝ[y]` and a polynomial that it does not divide. -/
lemma e101_bezout (Fp Pp : Polynomial (MvPolynomial (Fin 1) ℝ)) (hirr : Irreducible Fp)
    (hnd : ¬ Fp ∣ Pp) :
    ∃ r : MvPolynomial (Fin 1) ℝ, r ≠ 0 ∧
      ∃ a b : Polynomial (MvPolynomial (Fin 1) ℝ), Fp * a + Pp * b = Polynomial.C r := by
  by_cases hdeg : Fp.natDegree = 0
  · refine ⟨Fp.coeff 0, ?_, 1, 0, ?_⟩
    · intro h0
      apply hirr.ne_zero
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
    · rw [mul_one, mul_zero, add_zero]
      exact Polynomial.eq_C_of_natDegree_eq_zero hdeg
  · let K := FractionRing (MvPolynomial (Fin 1) ℝ)
    let φ := algebraMap (MvPolynomial (Fin 1) ℝ) K
    have hinj : Function.Injective φ := IsFractionRing.injective _ K
    have hprim : Fp.IsPrimitive := hirr.isPrimitive hdeg
    have hirrK : Irreducible (Fp.map φ) :=
      (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hirr
    have hndK : ¬ (Fp.map φ ∣ Pp.map φ) := fun h =>
      hnd ((hprim.dvd_iff_fraction_map_dvd_fraction_map K).mpr h)
    have hcop : IsCoprime (Fp.map φ) (Pp.map φ) := hirrK.coprime_iff_not_dvd.mpr hndK
    have hresK := Polynomial.resultant_ne_zero _ _ hcop
    simp only [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.resultant_map_map] at hresK
    refine ⟨Polynomial.resultant Fp Pp, fun h => hresK (by rw [h, map_zero]), ?_⟩
    obtain ⟨a, b, -, -, hab⟩ :=
      Polynomial.exists_mul_add_mul_eq_C_resultant Fp Pp le_rfl le_rfl (Or.inl hdeg)
    exact ⟨a, b, hab⟩

/-- Finitely many ordinates: the common zeros of an irreducible polynomial and a polynomial
that it does not divide have only finitely many second coordinates. -/
lemma e101_ordinates_finite (F P : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F) (hnd : ¬ F ∣ P) :
    {t : ℝ | ∃ v : Fin 2 → ℝ, v 1 = t ∧ MvPolynomial.eval v F = 0 ∧
      MvPolynomial.eval v P = 0}.Finite := by
  obtain ⟨r, hr, a, b, hab⟩ := e101_bezout (finSuccEquiv ℝ 1 F) (finSuccEquiv ℝ 1 P)
    ((MulEquiv.irreducible_iff (finSuccEquiv ℝ 1)).mpr hF)
    (fun h => hnd ((map_dvd_iff (finSuccEquiv ℝ 1)).mp h))
  have hr' : (uniqueAlgEquiv ℝ (Fin 1)) r ≠ 0 := fun h =>
    hr ((map_eq_zero_iff _ (uniqueAlgEquiv ℝ (Fin 1)).injective).mp h)
  refine (Polynomial.finite_setOfPred_isRoot hr').subset ?_
  rintro t ⟨v, rfl, h1, h2⟩
  change Polynomial.IsRoot _ _
  rw [Polynomial.IsRoot, OMA.R_Erdos101_erdos_101_R1.unique_eval]
  have key := congrArg (fun z => MvPolynomial.eval (fun _ : Fin 1 => v 1)
    (Polynomial.eval (MvPolynomial.C (v 0)) z)) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, map_add, map_mul] at key
  rw [← e101_eval_split F v, ← e101_eval_split P v, h1, h2, zero_mul, zero_mul, add_zero] at key
  exact key.symm

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3.H1 := by
  intro F P hF hP hnd
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hY := e101_ordinates_finite F P hF hnd
  have hX := e101_ordinates_finite (renameEquiv ℝ σ F) (renameEquiv ℝ σ P)
    ((MulEquiv.irreducible_iff (renameEquiv ℝ σ)).mpr hF)
    (fun h => hnd ((map_dvd_iff (renameEquiv ℝ σ)).mp h))
  refine ((hX.prod hY).preimage (f := fun p : ℝ² => (p 0, p 1)) ?_).subset ?_
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact OMA.R_Erdos101_erdos_101_R1.coordinates_eq h.1 h.2
  · rintro p ⟨h1, h2⟩
    have hσ : (fun i => p (σ i)) ∘ σ = fun i => p i := by
      funext i
      simp [σ]
    refine Set.mk_mem_prod ⟨fun i => p (σ i), by simp [σ], ?_, ?_⟩ ⟨fun i => p i, rfl, h1, h2⟩
    · rw [renameEquiv_apply, eval_rename, hσ]
      exact h1
    · rw [renameEquiv_apply, eval_rename, hσ]
      exact h2
-- Re-run after the statement or reduction merged upstream.
