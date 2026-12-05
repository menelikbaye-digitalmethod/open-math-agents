import Mathlib

/-!
# Orlicz spaces and phi-functions

Source: https://mathoverflow.net/questions/250738
Credit: @marcusbuffett
-/

namespace OMA.S_mo_250738

open MeasureTheory Set

/-- For symmetric unit jumps the modular kernel is a constant multiple of the truncated square. This bounded kernel gives a modular whose small values are square-integrated and whose large values contribute their measure. -/
theorem main : (∀ u : ℝ, (∫ z, min 1 ((u * z) ^ 2) ∂(Measure.dirac (1 : ℝ) + Measure.dirac (-1))) =
    2 * min 1 (u ^ 2)) ∧
  (∀ u : ℝ, 2 * min 1 (u ^ 2) ≤ 2) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ), Measurable f →
    (∫⁻ x, ENNReal.ofReal (min 1 (f x ^ 2)) ∂μ) =
      (∫⁻ x in {x | |f x| ≤ 1}, ENNReal.ofReal (f x ^ 2) ∂μ) + μ {x | 1 < |f x|} := by sorry

end OMA.S_mo_250738
