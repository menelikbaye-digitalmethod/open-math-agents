import Mathlib

/-! # Unital commutative dual Banach *-algebras whose weak-star closed ideals are principal
Source: https://mathoverflow.net/questions/415306
-/

namespace OMA.S_mo_415306

universe u v

/-- The weak-star topology is pulled back from the weak dual of the chosen predual. -/
noncomputable abbrev weakStarTopology {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {A E : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (e : A ≃ₗᵢ[𝕜] (E →L[𝕜] 𝕜)) : TopologicalSpace A :=
  TopologicalSpace.induced (fun a => (e a : WeakDual 𝕜 E)) inferInstance

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (A : Type u) (E : Type v)
      [NormedCommRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
      [StarRing A] [StarModule 𝕜 A] [ContinuousStar A]
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      (e : A ≃ₗᵢ[𝕜] (E →L[𝕜] 𝕜)),
      (∀ I : Ideal A, @IsClosed A (weakStarTopology e) (I : Set A) →
        ∃ p : A, p * p = p ∧ star p = p ∧ I = Ideal.span {p}) ↔
      (∀ I : Ideal A, @IsClosed A (weakStarTopology e) (I : Set A) →
        (∀ x ∈ I, star x ∈ I) ∧ Module.Projective A (A ⧸ I)) := by sorry

end OMA.S_mo_415306
