import Mathlib

open Filter
open scoped Topology

namespace OMA.S_arxiv_2412_11806

/-- The introductory reciprocity formula of Steven Finch,
*Popa's "Recurrent Sequences" and Reciprocity* (https://arxiv.org/abs/2412.11806).
An additive remainder tending to zero in the expansion of a positive
sequence gives a remainder of order (o(k^{-2})) in its reciprocal. -/
theorem main :
    ∀ (x : ℕ → ℝ) (α β C : ℝ), α ≠ 0 → (∀ k, 0 < x k) →
      Tendsto (fun k : ℕ => x k - (α * k + β * Real.log k + C)) atTop (𝓝 0) →
      Tendsto (fun k : ℕ => (k : ℝ) ^ 2 *
        ((x k)⁻¹ - (1 / (α * k) - β * Real.log k / (α ^ 2 * (k : ℝ) ^ 2) -
          C / (α ^ 2 * (k : ℝ) ^ 2)))) atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2412_11806
