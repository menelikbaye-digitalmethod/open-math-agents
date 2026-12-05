import Mathlib

/-!
# Recognizing complete $\sigma$-algebras

Source: https://mathoverflow.net/questions/289832
Credit: @faddat

Quoted from the question: Let `E` be a set, let `ℰ ⊂ ℱ` be two σ-algebras on `E`, and let
`𝒳 ⊂ ℱ` be a non-empty subset of `ℱ`. Let us say that `𝒳` is `ℰ`-complemented if
`∀ X ∈ 𝒳, ∃ X' ∈ 𝒳, X ⊔ X' ∈ ℰ`. Definition: an `(ℰ, ℱ)`-null class is an `ℰ`-complemented
`ℱ`-sigma-ideal. For instance, if `μ : ℰ → [0, +∞]` is a non-negative measure on `E`, then the
set `𝒩(μ) = {N ⊂ E | ∃ N' ∈ ℰ, N ⊂ N' & μ(N') = 0}` of `μ`-negligible sets is an
`(ℰ, 𝒫(E))`-null class.

Second question (the one formalised here): Suppose `𝒳` is an `(ℰ, 𝒫(E))`-null class. Does
there exist a measure `μ : ℰ → [0, +∞]` such that `𝒳 = 𝒩(μ)`?

Formalisation choices.
* `E` is a type `α`, the σ-algebra `ℰ` is a `MeasurableSpace α` structure, and `ℱ = 𝒫(E)` is
  the collection of all subsets, so `𝒳 : Set (Set α)`.
* `𝒳` is a `𝒫(E)`-sigma-ideal: non-empty (as required of `𝒳` in the question), a down set
  (every subset of a member is a member, as clarified by the asker in the comments) and closed
  under countable unions.
* `ℰ`-complemented: for every `X ∈ 𝒳` there is `X' ∈ 𝒳`, disjoint from `X` (the question
  writes the disjoint union `X ⊔ X'`), with `X ∪ X'` measurable.
* A measure `μ : ℰ → [0, +∞]` is a Mathlib `MeasureTheory.Measure α`; only its values on
  measurable sets are used, since `𝒩(μ)` is expressed exactly as in the question through a
  measurable `N'` with `N ⊆ N'` and `μ N' = 0`.
-/

namespace OMA.S_mo_289832

/-- Every `(ℰ, 𝒫(E))`-null class is the class of negligible sets of some measure on `ℰ`. -/
theorem main : ∀ (α : Type) [MeasurableSpace α] (X : Set (Set α)),
    X.Nonempty →
    (∀ A ∈ X, ∀ B : Set α, B ⊆ A → B ∈ X) →
    (∀ f : ℕ → Set α, (∀ n, f n ∈ X) → (⋃ n, f n) ∈ X) →
    (∀ A ∈ X, ∃ A' ∈ X, Disjoint A A' ∧ MeasurableSet (A ∪ A')) →
    ∃ μ : MeasureTheory.Measure α,
      X = {N : Set α | ∃ N' : Set α, MeasurableSet N' ∧ N ⊆ N' ∧ μ N' = 0} := by
  sorry

end OMA.S_mo_289832
