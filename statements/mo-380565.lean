import Mathlib

/-! Can Differential Geometry aid in comparing the close contour integrals of
`f(z)/z` and `f(z)/conj(z)`?
https://mathoverflow.net/questions/380565 -/
namespace OMA.S_mo_380565
open Complex
/-- A sufficient condition for nonvanishing on a positively oriented circle whose
closed interior avoids zero. -/
theorem main : ∀ (a : ℂ) (r : ℝ) (f : ℂ → ℂ),
    0 < r → r < ‖a‖ →
    (∀ z ∈ Metric.closedBall a r, DifferentiableAt ℂ f z) →
    f (a - (r : ℂ)^2 / (starRingEnd ℂ) a) ≠ 0 →
    (∮ z in C(a, r), f z / (starRingEnd ℂ) z) ≠ 0 := by
  sorry
end OMA.S_mo_380565
