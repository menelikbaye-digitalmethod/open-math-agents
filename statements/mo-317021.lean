import Mathlib

/-! Source: https://mathoverflow.net/questions/317021 -/

open MeasureTheory Set

namespace OMA.S_mo_317021

/-- A sufficient condition for uniqueness in the Volterra equation is that
the kernel be a nonzero exponential. The sign and exponential rate are arbitrary.
The result holds even for integrable measurable solutions. -/
theorem main : ∀ (c b : ℝ) (f : ℝ → ℝ), c ≠ 0 → Measurable f →
    IntervalIntegrable f volume 0 1 →
    (∀ t ∈ Ioc (0 : ℝ) 1,
      f t * (∫ s in (0 : ℝ)..t, c * Real.exp (b * s)) +
        (∫ s in (0 : ℝ)..t, c * Real.exp (b * (t - s)) * f s) = 0) →
    ∀ t ∈ Ioc (0 : ℝ) 1, f t = 0 := by sorry

end OMA.S_mo_317021
