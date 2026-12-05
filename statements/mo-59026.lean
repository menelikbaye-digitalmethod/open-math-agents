import Mathlib

/-!
The question asks for the meaning of the Cauchy integral theorem from the (co)homology point of
view. This file states the theorem for a disc: if f is continuous on the closed disc of radius R
about c and complex differentiable inside, then the integral of f over the boundary circle is 0.

Source: https://mathoverflow.net/questions/59026
-/

namespace OMA.S_mo_59026

/-- Cauchy's integral theorem for a disc. -/
theorem main : ∀ (f : ℂ → ℂ) (c : ℂ) (R : ℝ), 0 ≤ R → ContinuousOn f (Metric.closedBall c R) →
    (∀ z ∈ Metric.ball c R, DifferentiableAt ℂ f z) → circleIntegral f c R = 0 := by
  sorry

end OMA.S_mo_59026
