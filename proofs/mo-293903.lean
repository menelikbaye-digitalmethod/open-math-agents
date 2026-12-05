import OMAStatements.S_mo_293903
import Mathlib

namespace OMA.P293903

open Cardinal

/-- Extension of the identity on `R` between two algebraically closed `R`-fields with
equipotent transcendence bases. -/
theorem ext_equiv {R K₁ K₂ : Type} [Field R] [Field K₁] [Field K₂] [Algebra R K₁]
    [Algebra R K₂] [IsAlgClosed K₁] [IsAlgClosed K₂] {ι₁ ι₂ : Type} (v₁ : ι₁ → K₁)
    (v₂ : ι₂ → K₂) (h₁ : IsTranscendenceBasis R v₁) (h₂ : IsTranscendenceBasis R v₂)
    (e : ι₁ ≃ ι₂) :
    ∃ σ : K₁ ≃+* K₂, ∀ r : R, σ (algebraMap R K₁ r) = algebraMap R K₂ r := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v₁ h₁
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v₂ h₂
  let e' : Algebra.adjoin R (Set.range v₁) ≃ₐ[R] Algebra.adjoin R (Set.range v₂) :=
    h₁.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans h₂.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K₁ K₂ e'.toRingEquiv, fun r => ?_⟩
  have h1 : algebraMap R K₁ r =
      algebraMap (Algebra.adjoin R (Set.range v₁)) K₁ (algebraMap R _ r) := rfl
  have h2 : algebraMap R K₂ r =
      algebraMap (Algebra.adjoin R (Set.range v₂)) K₂ (algebraMap R _ r) := rfl
  rw [h1, h2, IsAlgClosure.equivOfEquiv_algebraMap]
  simp

/-- Over a field `R`, an algebraically closed field of cardinality larger than `#R` and `ℵ₀`
has transcendence bases of its own cardinality. -/
theorem card_basis {R K : Type} [Field R] [Field K] [Algebra R K] [IsAlgClosed K]
    (s : Set K) (hs : IsTranscendenceBasis R ((↑) : s → K)) (hR : #R < #K) (hK : ℵ₀ < #K) :
    #s = #K := by
  apply le_antisymm (mk_set_le s)
  by_contra h
  push Not at h
  have := IsAlgClosed.cardinal_le_max_transcendence_basis' ((↑) : s → K) hs
  exact absurd this (not_le.2 (max_lt (max_lt hR h) hK))

/-- A copy of a type, to carry a second algebra structure. -/
def Syn (K : Type) : Type := K

instance (K : Type) [Field K] : Field (Syn K) := inferInstanceAs (Field K)

instance (K : Type) [Field K] [IsAlgClosed K] : IsAlgClosed (Syn K) :=
  inferInstanceAs (IsAlgClosed K)

theorem step {R K : Type} [Field R] [Field K] [IsAlgClosed K] (f₁ f₂ : R →+* K)
    (hR : #R < #K) (hK : ℵ₀ < #K) : ∃ σ : K ≃+* K, ∀ r, σ (f₁ r) = f₂ r := by
  let : Algebra R K := f₁.toAlgebra
  let : Algebra R (Syn K) := (show R →+* Syn K from f₂).toAlgebra
  have hf₁ : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 f₁.injective
  have hf₂ : FaithfulSMul R (Syn K) :=
    (faithfulSMul_iff_algebraMap_injective R (Syn K)).2 f₂.injective
  obtain ⟨s₁, hs₁⟩ := exists_isTranscendenceBasis R K
  obtain ⟨s₂, hs₂⟩ := exists_isTranscendenceBasis R (Syn K)
  have c₁ := card_basis s₁ hs₁ hR hK
  have c₂ := card_basis (K := Syn K) s₂ hs₂ hR hK
  obtain ⟨e⟩ : Nonempty (s₁ ≃ s₂) := Cardinal.eq.1 (c₁.trans c₂.symm)
  obtain ⟨σ, hσ⟩ := ext_equiv _ _ hs₁ hs₂ e
  exact ⟨σ, hσ⟩


end OMA.P293903

open Cardinal OMA.P293903 in
theorem OMA.solution : type_of% @OMA.S_mo_293903.main := by
  intro K L _ _ _ _ δ₁ δ₂
  let K₀ := FractionRing (MvPolynomial ℕ K)
  let P := FractionRing (MvPolynomial (Set K₀) K₀)
  let Ω := AlgebraicClosure P
  let ι : K₀ →+* Ω := (algebraMap P Ω).comp (algebraMap K₀ P)
  let A : Algebra K Ω := (ι.comp (algebraMap K K₀)).toAlgebra
  let j : K₀ →ₐ[K] Ω := { ι with commutes' := fun _ => rfl }
  -- cardinalities
  let g : Set K₀ → Ω := fun S => algebraMap P Ω (algebraMap (MvPolynomial (Set K₀) K₀) P
    (MvPolynomial.X S))
  have hg : Function.Injective g := by
    intro a b hab
    have := (algebraMap P Ω).injective hab
    have := IsFractionRing.injective (MvPolynomial (Set K₀) K₀) P this
    exact MvPolynomial.X_injective this
  have hK₀Ω : #K₀ < #Ω := (cantor _).trans_le (by rw [← mk_set]; exact mk_le_of_injective hg)
  have hK₀ : ℵ₀ ≤ #K₀ := by
    have : Infinite K₀ := Infinite.of_injective _ (algebraMap K K₀).injective
    exact aleph0_le_mk K₀
  have hL : #L < #Ω := (mk_le_of_injective δ₁.toRingHom.injective).trans_lt hK₀Ω
  have hΩ : ℵ₀ < #Ω := hK₀.trans_lt hK₀Ω
  obtain ⟨σ, hσ⟩ := step (ι.comp δ₁.toRingHom) (ι.comp δ₂.toRingHom) hL hΩ
  refine ⟨Ω, inferInstance, A, j, AlgEquiv.ofRingEquiv (f := σ) fun k => ?_, fun x => hσ x⟩
  change σ (ι (algebraMap K K₀ k)) = ι (algebraMap K K₀ k)
  have := hσ (algebraMap K L k)
  simpa using this
