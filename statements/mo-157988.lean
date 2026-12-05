import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Midpoint-rule error for differentiable functions

Source: https://mathoverflow.net/questions/157988
Credit: @MMexicann
-/

open Filter Finset
open scoped Topology

namespace OMA.S_mo_157988

/-- The differentiability assumption includes finite one-sided derivatives at the endpoints.
The limit expresses a midpoint-rule error of order little-o of one over the number of intervals. -/
theorem main :
    ∀ f : ℝ → ℝ, DifferentiableOn ℝ f (Set.Icc 0 1) →
      Tendsto (fun n : ℕ => (n : ℝ) *
        ((∑ i ∈ range n, f (((i : ℝ) + 1 / 2) / n)) / n -
          ∫ x in (0 : ℝ)..1, f x)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_157988
