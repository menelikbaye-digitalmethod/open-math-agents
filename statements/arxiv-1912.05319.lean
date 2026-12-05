import Mathlib

/-!
# The self-correcting iteration α ↦ α + sin α for π

Source: https://arxiv.org/abs/1912.05319, Theorem 2 (cubic convergence) and Theorem 6
(convergent sequences) (Tsz-Wo Sze, "A Fast Self-correcting π Algorithm")

* If |π - α| < ε < 1, then |π - (α + sin α)| < ε³/6.
* For any real a₀ with a₀ ≢ 0 (mod 2π), the sequence a_{k+1} = a_k + sin a_k converges to a
  limit congruent to π modulo 2π.
-/

namespace OMA.S_arxiv_1912_05319

open Filter Topology

theorem main :
    (∀ α ε : ℝ, |Real.pi - α| < ε → ε < 1 →
      |Real.pi - (α + Real.sin α)| < ε ^ 3 / 6) ∧
    (∀ a : ℕ → ℝ, (∀ k, a (k + 1) = a k + Real.sin (a k)) →
      (∀ n : ℤ, a 0 ≠ 2 * Real.pi * n) →
      ∃ n : ℤ, Tendsto a atTop (𝓝 (Real.pi + 2 * Real.pi * n))) := by
  sorry

end OMA.S_arxiv_1912_05319
