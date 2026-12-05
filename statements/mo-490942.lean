import Mathlib

/-!
The question asks for a Tonelli theorem for Riemann integration. This file states the Lebesgue
version it would mirror, on ℝ × ℝ: for a measurable f with values in [0, ∞], the two iterated
integrals ∫∫ f(x, y) dy dx and ∫∫ f(x, y) dx dy agree.

Source: https://mathoverflow.net/questions/490942
-/

namespace OMA.S_mo_490942

open MeasureTheory

/-- Tonelli's theorem on ℝ × ℝ. -/
theorem main : ∀ f : ℝ → ℝ → ENNReal, AEMeasurable (Function.uncurry f) (volume.prod volume) →
    ∫⁻ x, ∫⁻ y, f x y = ∫⁻ y, ∫⁻ x, f x y := by
  sorry

end OMA.S_mo_490942
