import Mathlib

/-!
# Iterating the chain flare inequality

Matt Clay, *Chain flaring and L²-torsion of free-by-cyclic groups*,
Lemma 2.2, all three conclusions.
https://arxiv.org/abs/2107.09775

The lemma uses the chain flare inequality CFH2 on the forward-invariant
saturation of the cone about the hyperbolic submodule. Here A is the
chain operator and S is that invariant set. One-step decay and growth
give exponential estimates, and every iterated operator flares.
-/

namespace OMA.S_arxiv_2107_09775

theorem main : ∀ {E : Type*} [SeminormedAddCommGroup E] (A : E → E) (S : Set E)
    (hS : Set.MapsTo A S S) (lam : ℝ) (hlam : 1 < lam)
    (flare : ∀ x ∈ S, lam * ‖A x‖ ≤ max ‖A (A x)‖ ‖x‖)
    (x : E) (hx : x ∈ S),
    (∀ j : ℕ, 1 ≤ j →
      lam * ‖A^[j] x‖ ≤ ‖A^[j - 1] x‖ → lam ^ j * ‖A^[j] x‖ ≤ ‖x‖) ∧
    (∀ j : ℕ, 1 ≤ j →
      lam * ‖x‖ ≤ ‖A x‖ → lam ^ j * ‖x‖ ≤ ‖A^[j] x‖) ∧
    (∀ n : ℕ, 1 ≤ n →
      lam ^ n * ‖A^[n] x‖ ≤ max ‖A^[2 * n] x‖ ‖x‖) := by
  sorry

end OMA.S_arxiv_2107_09775
