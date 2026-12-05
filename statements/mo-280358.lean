import Mathlib

namespace OMA.S_mo_280358

/-- MathOverflow 280358, "Can a spectral projection fail to preserve a closed invariant subspace of
its parent operator?"  https://mathoverflow.net/questions/280358

Let `X` be a complex Banach space, `T : X → X` bounded, and `σ₁, σ₂` disjoint compact sets with
`σ₁ ∪ σ₂ = σ(T)`. Let `P` be the spectral (Riesz) projection of `T` over `σ₁`. Must `P` preserve
every closed `T`-invariant subspace?

The Riesz projection is characterised as the idempotent `P` commuting with `T` such that `T`
restricted to `ran P` has spectrum in `σ₁` and `T` restricted to `ker P` has spectrum in `σ₂`;
we express the latter as bijectivity of `T - z` on `ran P` for `z ∉ σ₁` and on `ker P` for
`z ∉ σ₂` (these subspaces are closed, so the inverse is automatically bounded). We state the
asked implication. -/
theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : X →L[ℂ] X) (σ₁ σ₂ : Set ℂ), IsCompact σ₁ → IsCompact σ₂ → Disjoint σ₁ σ₂ →
    σ₁ ∪ σ₂ = spectrum ℂ T →
    ∀ P : X →L[ℂ] X, P * P = P → P * T = T * P →
    (∀ z ∉ σ₁, ∀ y ∈ Set.range P, ∃! x, x ∈ Set.range P ∧ T x - z • x = y) →
    (∀ z ∉ σ₂, ∀ y, P y = 0 → ∃! x, P x = 0 ∧ T x - z • x = y) →
    ∀ M : Submodule ℂ X, IsClosed (M : Set X) → (∀ x ∈ M, T x ∈ M) → ∀ x ∈ M, P x ∈ M := by
  sorry

end OMA.S_mo_280358
