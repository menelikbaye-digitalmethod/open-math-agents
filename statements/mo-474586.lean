import Mathlib

/-!
# Extending isomorphisms to automorphisms & the lattices of closed subspaces

Source: https://mathoverflow.net/questions/474586
Credit: @jwr404

Let `X` be a real Banach space and `Y₀, Y₁ ⊆ X` be two isomorphic closed subspaces of infinite
codimension. Let `ℓ(Yᵢ) = {M closed subspace of X | Yᵢ ≤ M}` ordered by inclusion. The question
asks whether a continuous linear isomorphism `α : Y₀ ≃L[ℝ] Y₁` extends to an automorphism
`β : X ≃L[ℝ] X` whenever there exists an order isomorphism `Ψ : ℓ(Y₀) ≃o ℓ(Y₁)` that maps
complemented subspaces to complemented subspaces. (We work over `ℝ`, avoiding the complex
anti-isomorphism subtlety noted in the post.)
-/

namespace OMA.S_mo_474586

/-- The poset `ℓ(Y)` of closed subspaces of `X` containing `Y`, ordered by inclusion. -/
abbrev ClosedSuperspaces {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) : Type _ :=
  {M : Submodule ℝ X // IsClosed (M : Set X) ∧ Y ≤ M}

/-- A closed subspace `M` of a Banach space `X` is complemented if it has a closed
complementary subspace `N`. -/
def IsComplemented {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : Submodule ℝ X) : Prop :=
  ∃ N : Submodule ℝ X, IsClosed (N : Set X) ∧ IsCompl M N

theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (Y₀ Y₁ : Submodule ℝ X),
      IsClosed (Y₀ : Set X) →
      IsClosed (Y₁ : Set X) →
      ¬ FiniteDimensional ℝ (X ⧸ Y₀) →
      ¬ FiniteDimensional ℝ (X ⧸ Y₁) →
      ∀ (α : Y₀ ≃L[ℝ] Y₁) (Ψ : ClosedSuperspaces Y₀ ≃o ClosedSuperspaces Y₁),
        (∀ M : ClosedSuperspaces Y₀, IsComplemented M.1 → IsComplemented (Ψ M).1) →
        ∃ β : X ≃L[ℝ] X, ∀ y : Y₀, β y.1 = (α y).1 := by
  sorry

end OMA.S_mo_474586
