import Mathlib

/-! Source: https://mathoverflow.net/questions/237823 -/

namespace OMA.S_mo_237823

open Complex

/-- The reflection quotient has reciprocal values at conjugate points and is complex differentiable exactly where the derivative of its reflected denominator vanishes, away from zeros. -/
theorem main : ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableAt ℂ f z → DifferentiableAt ℂ f (star z) →
  f z ≠ 0 → f (star z) ≠ 0 →
  let F := fun w => f w / f (star w)
  F z * F (star z) = 1 ∧
  (DifferentiableAt ℂ F z ↔ deriv f (star z) = 0) := by sorry

end OMA.S_mo_237823
