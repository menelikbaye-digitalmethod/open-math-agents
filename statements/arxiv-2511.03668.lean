import Mathlib

/-!
# Borsuk's conjecture for two-distance sets

Source: https://arxiv.org/abs/2511.03668
Credit: @petepp2

A two-distance set is a set of points with at most two distinct pairwise distances. Borsuk's
conjecture fails in high dimensions, with two-distance counterexamples in dimension `64`
and above, and it holds in dimensions at most `3`. Its analogue for two-distance sets remains
open in dimensions `4` to `63`: can every two-distance set in `ℝ^d` be partitioned into `d + 1`
parts of smaller diameter?

We state the conjecture for all `d ≤ 63` (the cases `d ≤ 3` are known). Two-distance sets are
finite, and we ask for at least two points so that the diameter is positive.
-/

namespace OMA.S_arxiv_2511_03668

/-- arXiv 2511.03668: Borsuk's conjecture holds for two-distance sets in dimension at most `63`. -/
theorem main : ∀ d : ℕ, d ≤ 63 → ∀ X : Finset (EuclideanSpace ℝ (Fin d)), 2 ≤ X.card →
    (∃ a b : ℝ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
    ∃ f : EuclideanSpace ℝ (Fin d) → Fin (d + 1), ∀ i,
      Metric.diam {x | x ∈ X ∧ f x = i} < Metric.diam (X : Set (EuclideanSpace ℝ (Fin d))) := by
  sorry

end OMA.S_arxiv_2511_03668
