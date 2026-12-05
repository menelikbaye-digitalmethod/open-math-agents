import Mathlib

/-!
# Uniformly bounded return gaps for the irrational circle factor

Alexandre A. P. Rodrigues and Bruno F. Gonçalves, *On the dynamics of rotating
rank-one strange attractors families*, equation (7.1) in the proof of Theorem B.
https://arxiv.org/abs/2408.09910

In circle coordinates conjugating the factor to an irrational rotation, its
nth iterate at the starting point e(r) is e(r + n • a). Every arc of fixed
positive radius admits an increasing sequence of visit times with bounded
gaps. The bound is uniform over the starting point and the center of the arc.
-/

namespace OMA.S_arxiv_2408_09910

abbrev Circle := AddCircle (2 * Real.pi)

theorem main : ∀ (a : ℝ), Irrational (a / (2 * Real.pi)) →
    ∀ (e : Circle ≃ₜ Circle) (τ : ℝ), 0 < τ →
    ∃ N : ℕ, ∀ r s : Circle, ∃ visits : ℕ → ℕ,
      0 < visits 0 ∧ visits 0 < N ∧ StrictMono visits ∧
      (∀ j, visits (j + 1) - visits j < N) ∧
      (∀ j, dist (e (r + visits j • (a : Circle))) s < τ) := by
  sorry

end OMA.S_arxiv_2408_09910
