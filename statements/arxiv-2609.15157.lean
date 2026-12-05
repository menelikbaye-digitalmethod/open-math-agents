import Mathlib

/-!
# The radial fluctuation vanishes exactly in the pure model

Masoud Badiei Khuzani, *Spectral Gap Bounds for Langevin Dynamics in Mixed
Spherical Spin Glasses*, equation (8) and its equality case.
https://arxiv.org/abs/2609.15157

The finite support consists of the degrees with strictly positive mixture
weights. The radial variance is the second moment of the degree minus
the square of its first moment. It is nonnegative and vanishes exactly
when the degree support is a singleton.
-/

namespace OMA.S_arxiv_2609_15157

theorem main : ∀ (P : Finset ℕ) (γ : ℕ → ℝ),
    (∀ p ∈ P, Even p ∧ 4 ≤ p ∧ 0 < γ p ^ 2) →
    (∑ p ∈ P, γ p ^ 2) = 1 →
    let v := (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) -
      (∑ p ∈ P, (p : ℝ) * γ p ^ 2) ^ 2
    0 ≤ v ∧ (v = 0 ↔ ∃ p, P = {p}) := by
  sorry

end OMA.S_arxiv_2609_15157
