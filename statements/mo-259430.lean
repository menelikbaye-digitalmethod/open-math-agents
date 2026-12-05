import Mathlib

/-!
The question asks for a metric probability space and a set of positive measure whose density stays
away from 0 and 1. In finite dimensions this cannot happen, by the Lebesgue density theorem. This
file states that theorem on ℝ: for any set s, at almost every point x of s the ratio
λ(s ∩ B(x, r)) / λ(B(x, r)) tends to 1 as r → 0⁺.

Source: https://mathoverflow.net/questions/259430
-/

namespace OMA.S_mo_259430

open MeasureTheory Filter Topology

/-- The Lebesgue density theorem on ℝ. -/
theorem main : ∀ s : Set ℝ, ∀ᵐ x ∂(volume.restrict s),
    Tendsto (fun r => volume (s ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
      (𝓝[>] 0) (𝓝 1) := by
  sorry

end OMA.S_mo_259430
