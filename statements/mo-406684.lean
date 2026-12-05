import Mathlib

/-!
The question asks whether Rademacher's theorem can be proved with the rising sun lemma. This file
states Rademacher's theorem on ℝ: a Lipschitz function f : ℝ → ℝ is differentiable at almost every
point.

Source: https://mathoverflow.net/questions/406684
-/

namespace OMA.S_mo_406684

open MeasureTheory

/-- Rademacher's theorem on ℝ. -/
theorem main : ∀ (C : NNReal) (f : ℝ → ℝ), LipschitzWith C f →
    ∀ᵐ x ∂(volume : Measure ℝ), DifferentiableAt ℝ f x := by
  sorry

end OMA.S_mo_406684
