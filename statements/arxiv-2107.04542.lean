import Mathlib

/-!
# Total variation on a finite sample space

Justus Hibshman and Tim Weninger, *Higher Order Imprecise Probabilities and
Statistical Testing*, Section 2.5, the finite half-L¹ identity.
https://arxiv.org/abs/2107.04542

For probability distributions on a finite sample space with all subsets measurable,
the supremum of the absolute probability difference over events is half the sum
of the absolute differences of their point masses.
-/

namespace OMA.S_arxiv_2107_04542

open scoped BigOperators

theorem main : ∀ (Ω : Type) [Fintype Ω] (p q : Ω → ℝ),
    (∀ ω, 0 ≤ p ω) → (∀ ω, 0 ≤ q ω) →
    (∑ ω, p ω) = 1 → (∑ ω, q ω) = 1 →
    sSup (Set.range (fun E : Finset Ω => |(∑ ω ∈ E, p ω) - ∑ ω ∈ E, q ω|)) =
      (∑ ω, |p ω - q ω|) / 2 := by
  sorry

end OMA.S_arxiv_2107_04542
