import Mathlib

/-!
The question asks how to approximate the integral of a Gaussian function over a parallelepiped. This
file states the classical one-dimensional evaluation such approximations are measured against, the
Gaussian integral: for b > 0, ∫_ℝ e^(−b x²) dx = √(π / b).

Source: https://mathoverflow.net/questions/396240
-/

namespace OMA.S_mo_396240

/-- The Gaussian integral. -/
theorem main : ∀ b : ℝ, 0 < b → ∫ x : ℝ, Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) := by
  sorry

end OMA.S_mo_396240
