import Mathlib

/-!
# Full free product of B(H_i)

Source: https://mathoverflow.net/questions/260542 (Chris Ramsey, 25 January 2017).

The question asks whether the full (universal) unital free product over ℂ of algebras
`B(H_1) *_ℂ ... *_ℂ B(H_n)` is not `*-isomorphic` to `B(K)` for any complex Hilbert space `K`.
The answer is yes: even for two copies of `B(ℂ²) ≃ M₂(ℂ)` (here `M2 := Matrix (Fin 2) (Fin 2) ℂ`),
any unital complex `*-algebra` `A` satisfying the universal property of the full unital free
product `M2 *_ℂ M2` — meaning it is equipped with unital `*-homomorphisms` `ι₁, ι₂ : M2 →⋆ₐ[ℂ] A`
such that every pair `π₁, π₂ : M2 →⋆ₐ[ℂ] M2` extends to a unital `*-homomorphism`
`ρ : A →⋆ₐ[ℂ] M2` with `ρ ∘ ι₁ = π₁` and `ρ ∘ ι₂ = π₂` — is not `*-isomorphic` to `K →L[ℂ] K`
(`B(K)`) for any complex Hilbert space `K`.

Note: the full C*-algebraic unital free product `B(ℂ²) *_{ℂ,full} B(ℂ²)` (as well as the
algebraic unital free product) satisfies this universal property, so the hypotheses are
satisfied and non-vacuous.
-/

namespace OMA.S_mo_260542

/-- `M2` models `B(ℂ²)`, the `*-algebra` of `2 × 2` complex matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- Any unital complex `*-algebra` `A` with the universal property of `M2 *_ℂ M2` is not
`*-isomorphic` to `B(K)` (`K →L[ℂ] K`) for any complex Hilbert space `K`. -/
theorem main :
    ∀ (A K : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (ι₁ ι₂ : M2 →⋆ₐ[ℂ] A),
      (∀ (π₁ π₂ : M2 →⋆ₐ[ℂ] M2),
        ∃ ρ : A →⋆ₐ[ℂ] M2, ρ.comp ι₁ = π₁ ∧ ρ.comp ι₂ = π₂) →
      ¬ Nonempty (A ≃⋆ₐ[ℂ] (K →L[ℂ] K)) := by
  sorry

end OMA.S_mo_260542
