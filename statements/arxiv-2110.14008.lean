import Mathlib

/-!
# Total variation bound from a strong stationary time

Lionel Levine and Feng Liang, *Exact sampling and fast mixing of Activated
Random Walk*, the total variation bound in the proof of Theorem 3.
https://arxiv.org/abs/2110.14008

For a strong stationary time, the contribution of the completed event
to each state probability is the stationary mass times the completion
probability. Pointwise domination by these masses bounds the total
variation distance by the probability that the event has yet to occur.
-/

namespace OMA.S_arxiv_2110_14008

theorem main : ∀ (V : Type) [Fintype V] (joint : stdSimplex ℝ (V × Bool))
    (π : stdSimplex ℝ V),
    let q := ∑ ξ, joint.val (ξ, true)
    (∀ ξ, joint.val (ξ, true) = q * π.val ξ) →
    (∑ ξ, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0) ≤
      ∑ ξ, joint.val (ξ, false) := by
  sorry

end OMA.S_arxiv_2110_14008
