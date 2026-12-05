import Mathlib

/-! # How to regard negative PSH function with neat analytic singularities as a generalization of Green-type function?
Source: https://mathoverflow.net/questions/351771
-/
namespace OMA.S_mo_351771

/-- On the unit disc with pole at zero, the negative PSH function `2 log |z|²` (value minus infinity at the pole) has neat analytic singularities with generator `z` and coefficient 2. Even its punctured-disc lower Green inequality is impossible. -/
theorem main : ¬ ∃ A : ℂ → ℝ, ContinuousOn A {z : ℂ | ‖z‖ < 1} ∧
    ∀ z : ℂ, ‖z‖ < 1 → z ≠ 0 →
      Real.log (‖z‖ ^ 2) + A z ≤ 2 * Real.log (‖z‖ ^ 2) := by sorry

end OMA.S_mo_351771
