import Mathlib

/-!
# The fixed-point ideal of an automorphism commuting with a simple derivation

Source: https://arxiv.org/abs/2606.16810, Corollary 4 of
*Simple Derivations and Isotropy on Danielewski-Type Algebras*, by Rene Baltazar.

If a simple derivation `D` commutes with an algebra automorphism `σ`, then either
`σ` is the identity or the differences `σ a - a` generate the unit ideal.
Simplicity means that the only ideals stable under `D` are zero and the unit ideal.
-/

namespace OMA.S_arxiv_2606_16810

theorem main : ∀ {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (σ : A ≃ₐ[k] A),
    (∀ I : Ideal A, (∀ a ∈ I, D a ∈ I) → I = ⊥ ∨ I = ⊤) →
    (∀ a, D (σ a) = σ (D a)) →
    σ = AlgEquiv.refl ∨ Ideal.span (Set.range fun a => σ a - a) = ⊤ := by
  sorry

end OMA.S_arxiv_2606_16810
