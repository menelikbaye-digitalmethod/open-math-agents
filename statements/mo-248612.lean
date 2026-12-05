import Mathlib

/-!
The question asks whether the mean value property at one fixed radius already forces harmonicity.
This file states the classical direction that holds at every radius, the mean value property of
harmonic functions: if f : ℂ → ℝ is harmonic on a neighborhood of the closed disc of radius R about
c, then the average of f over the circle of radius R about c equals f(c).

Source: https://mathoverflow.net/questions/248612
-/

namespace OMA.S_mo_248612

/-- The mean value property of harmonic functions. -/
theorem main : ∀ (f : ℂ → ℝ) (c : ℂ) (R : ℝ), InnerProductSpace.HarmonicOnNhd f (Metric.closedBall c |R|) →
    Real.circleAverage f c R = f c := by
  sorry

end OMA.S_mo_248612
