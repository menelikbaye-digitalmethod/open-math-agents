import Mathlib

/-!
# The target function for collinear-free point sets is decreasing in k

Source: https://arxiv.org/abs/1809.06451 (Chaya Keller, Shakhar Smorodinsky, A New Lower Bound on
Hadwiger-Debrunner Numbers in the Plane; Section 3.4, An application to a hypergraph coloring
problem, the paragraph right before the proposition on sets with no q+1 collinear points)

> the target function that should be optimized becomes
> k ↦ (k − k/q) / (k − (k−q+1)/k − 1),
> in the range k ≥ q. It can be easily checked that in the examined range, the function is
> decreasing, and so we choose k = q. As a result, the target function becomes
> T = 1 + 1/(q^2 − q − 1)

What is stated: for every integer q ≥ 3 (the range q ≥ 3 of the proposition that this paragraph
introduces), the function k ↦ (k − k/q)/(k − (k−q+1)/k − 1) is strictly decreasing on the real
half-line [q, ∞) (in particular on the integers k ≥ q), and its value at k = q equals
1 + 1/(q^2 − q − 1). Both claims of the quoted text are stated; nothing about the probabilistic
construction itself is stated.

Conventions: q is a natural number cast to ℝ, k ranges over ℝ; `target q k` is the displayed
function with real division (all denominators are positive for 3 ≤ q ≤ k, since
k − (k−q+1)/k − 1 = (k^2 − 2k + q − 1)/k); decreasing = `StrictAntiOn` on `Set.Ici q`.
-/

namespace OMA.S_arxiv_1809_06451

/-- The target function `k ↦ (k − k/q)/(k − (k−q+1)/k − 1)` of the paper. -/
noncomputable def target (q k : ℝ) : ℝ := (k - k / q) / (k - (k - q + 1) / k - 1)

theorem main : ∀ q : ℕ, 3 ≤ q →
    StrictAntiOn (target q) (Set.Ici (q : ℝ)) ∧
    target q q = 1 + 1 / ((q : ℝ) ^ 2 - q - 1) := by
  sorry

end OMA.S_arxiv_1809_06451
