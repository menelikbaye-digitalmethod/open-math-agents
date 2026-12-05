import OMAStatements.S_mo_443589
import Mathlib

namespace Aux443589
open MvPolynomial

lemma gen {R : Type*} [CommRing R] {t : ℕ} (I : Ideal R) (v : Fin t → I)
    (hv : Function.Surjective (Fintype.linearCombination R v)) (G : Set (Fin t → R))
    (hG : Submodule.span R G = LinearMap.ker (Fintype.linearCombination R v)) :
    RingHom.ker (MvPolynomial.aeval (fun i => SymmetricAlgebra.ι R I (v i))).toRingHom =
      Ideal.span ((Fintype.linearCombination R
        (fun i : Fin t => (X i : MvPolynomial (Fin t) R))) '' G) := by
  classical
  set L := Fintype.linearCombination R (fun i : Fin t => (X i : MvPolynomial (Fin t) R)) with hL
  set J : Ideal (MvPolynomial (Fin t) R) := Ideal.span (L '' G) with hJ
  set π := Fintype.linearCombination R v with hπ
  set φ := MvPolynomial.aeval (R := R) (fun i => SymmetricAlgebra.ι R I (v i)) with hφ
  have hφL : ∀ c : Fin t → R, φ (L c) = SymmetricAlgebra.ι R I (π c) := by
    intro c
    simp only [hL, hπ, hφ, Fintype.linearCombination_apply, map_sum, map_smul, aeval_X]
  apply le_antisymm
  · -- kernel inside J
    let q : (Fin t → R) →ₗ[R] (MvPolynomial (Fin t) R ⧸ J) :=
      (Ideal.Quotient.mkₐ R J).toLinearMap ∘ₗ L
    have hq : LinearMap.ker π ≤ LinearMap.ker q := by
      rw [← hG, Submodule.span_le]
      intro g hg
      show q g = 0
      show Ideal.Quotient.mk J (L g) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨g, hg, rfl⟩
    let f : I →ₗ[R] (MvPolynomial (Fin t) R ⧸ J) :=
      (LinearMap.ker π).liftQ q hq ∘ₗ (π.quotKerEquivOfSurjective hv).symm.toLinearMap
    have hf : ∀ c, f (π c) = q c := by
      intro c
      have : (π.quotKerEquivOfSurjective hv).symm (π c) = Submodule.Quotient.mk c := by
        rw [LinearEquiv.symm_apply_eq]
        rfl
      show (LinearMap.ker π).liftQ q hq ((π.quotKerEquivOfSurjective hv).symm (π c)) = q c
      rw [this]
      rfl
    let ψ := SymmetricAlgebra.lift f
    have hcomp : ψ.comp φ = Ideal.Quotient.mkₐ R J := by
      apply MvPolynomial.algHom_ext
      intro i
      have h1 : φ (X i) = SymmetricAlgebra.ι R I (v i) := by simp [hφ]
      have h2 : v i = π (Pi.single i 1) := by
        simp [hπ, Fintype.linearCombination_apply, Pi.single_apply]
      have h3 : L (Pi.single i 1) = X i := by
        simp [hL, Fintype.linearCombination_apply, Pi.single_apply]
      show ψ (φ (X i)) = _
      rw [h1, SymmetricAlgebra.lift_ι_apply, h2, hf]
      show Ideal.Quotient.mk J (L (Pi.single i 1)) = _
      rw [h3]
      rfl
    intro p hp
    have hp' : φ p = 0 := hp
    have : Ideal.Quotient.mkₐ R J p = 0 := by
      rw [← hcomp]
      show ψ (φ p) = 0
      rw [hp', map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  · rw [hJ, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    show φ (L g) = 0
    rw [hφL]
    have : g ∈ LinearMap.ker π := by
      rw [← hG]; exact Submodule.subset_span hg
    rw [LinearMap.mem_ker.1 this, map_zero]

end Aux443589

theorem OMA.solution : type_of% @OMA.S_mo_443589.main := by
  intro k _ n t B _ d R m I v G hG φ
  refine Aux443589.gen I v ?_ G hG
  intro x
  have hx : x.1 ∈ Submodule.span R (Set.range m) := x.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, hc⟩ := hx
  refine ⟨c, ?_⟩
  apply Subtype.ext
  rw [← hc, Fintype.linearCombination_apply]
  simp [v]
