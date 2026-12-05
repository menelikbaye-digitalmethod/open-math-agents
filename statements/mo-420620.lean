import Mathlib

/-!
# Differentiable real maps preserving the standard Gaussian

Source: https://mathoverflow.net/questions/420620
Credit: @artnoage

The primary question concerns differentiability on the real line. The hypothesis
on the distribution of the transformed variable is expressed as equality of
the pushforward and the original standard Gaussian measure.
-/

namespace OMA.S_mo_420620

open MeasureTheory ProbabilityTheory

theorem main :
    ∀ f : ℝ → ℝ, Differentiable ℝ f →
      Measure.map f (gaussianReal 0 1) = gaussianReal 0 1 →
      (∀ x : ℝ, f x = x) ∨ (∀ x : ℝ, f x = -x) := by
  sorry

end OMA.S_mo_420620
