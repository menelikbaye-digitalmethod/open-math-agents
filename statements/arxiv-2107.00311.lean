import Mathlib

/-!
# A countable cover with pairwise disjoint half-radius balls

Robert Baumgarth, Baptiste Devyver and Batu Güneysu, *Estimates for the
covariant derivative of the heat semigroup on differential forms, and
covariant Riesz transforms*, the covering construction in Appendix B
before Lemma B.1.
https://arxiv.org/abs/2107.00311

At the scale r = √t, maximal r-separated centers furnish an open cover by
radius-r balls. The half-radius balls are pairwise disjoint, and separability
makes the family countable.
-/

namespace OMA.S_arxiv_2107_00311

open Set TopologicalSpace

theorem main : ∀ (M : Type) [MetricSpace M] [SeparableSpace M],
    ∀ r : ℝ, 0 < r →
    ∃ S : Set M, Maximal (fun T : Set M => T.Pairwise (fun x y => r ≤ dist x y)) S ∧
      S.Countable ∧ (⋃ x ∈ S, Metric.ball x r) = univ ∧
      S.PairwiseDisjoint (fun x => Metric.ball x (r / 2)) := by
  sorry

end OMA.S_arxiv_2107_00311
