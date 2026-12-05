import Mathlib

/-!
# An algebra isomorphic to a proper quotient of itself

Source: https://arxiv.org/abs/2610.25845, Proposition 2.1 and the example of Bass quoted
after Theorem 1.2 (Mohsen Asgharzadeh and Elham Mahdavi, "Embedding into Quotient")

Let `A` be a commutative `R`-algebra and `J ≠ 0` an ideal of `A`. If `A ≅ A/J` as
`R`-algebras, then `A` has a surjective `R`-algebra endomorphism that is not injective,
and `A` is not isomorphic to `A/J` as an `A`-module.

Such algebras exist: for the polynomial ring `A = R[X₀, X₁, …]` in countably many
variables over a nontrivial commutative ring `R`, there is an `R`-algebra isomorphism
`A ≅ A/(X₀)` (so the finite generation hypothesis in Bass's question cannot be dropped).
-/

namespace OMA.S_arxiv_2610_25845

/-- Proposition 2.1, together with Bass's example `R[X₀, X₁, …] ≅ R[X₀, X₁, …]/(X₀)`. -/
theorem main :
    (∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (J : Ideal A), J ≠ ⊥ →
      Nonempty (A ≃ₐ[R] A ⧸ J) →
      (∃ f : A →ₐ[R] A, Function.Surjective f ∧ ¬ Function.Injective f) ∧
        IsEmpty (A ≃ₗ[A] A ⧸ J)) ∧
    (∀ (R : Type) [CommRing R],
      Nonempty (MvPolynomial ℕ R ≃ₐ[R]
        MvPolynomial ℕ R ⧸ Ideal.span {(MvPolynomial.X 0 : MvPolynomial ℕ R)})) := by
  sorry

end OMA.S_arxiv_2610_25845
