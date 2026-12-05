import Mathlib

/-!
# A uniform bound on a quadratic geometrically weighted sum

Haishan Ye and Xiangyu Chang, *Optimal Decentralized Composite Optimization for Convex
Functions*, Appendix A, Lemma 14.
https://arxiv.org/abs/2312.15845

The partial sums of the sequence with terms (t + 4)² / 4ᵗ, starting at index one,
are bounded above by 14 independently of the iteration horizon.
-/

namespace OMA.S_arxiv_2312_15845

theorem main : ∀ T : ℕ,
    (∑ t ∈ Finset.Ico 1 T, ((t : ℝ) + 4)^2 * (1 / 4 : ℝ)^t) ≤ 14 := by
  sorry

end OMA.S_arxiv_2312_15845
