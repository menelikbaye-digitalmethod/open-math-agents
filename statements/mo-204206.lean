import Mathlib

/-!
The question asks for exact results about Hausdorff measure. The basic exact result is stated here: on
ℝⁿ (as functions Fin n → ℝ) the n-dimensional Hausdorff measure coincides with Lebesgue measure.

Source: https://mathoverflow.net/questions/204206
-/

namespace OMA.S_mo_204206

open MeasureTheory

/-- The n-dimensional Hausdorff measure on ℝⁿ is Lebesgue measure. -/
theorem main : ∀ n : ℕ, (Measure.hausdorffMeasure (n : ℝ) : Measure (Fin n → ℝ)) = volume := by
  sorry

end OMA.S_mo_204206
