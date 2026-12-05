import Mathlib

/-! Source: https://mathoverflow.net/questions/247688 -/

namespace OMA.S_mo_247688

open MeasureTheory
open scoped ContDiff

/-- A smooth compactly supported radial probability kernel in each dimension,
with a single bound on the integral of the gradient norm. -/
theorem main : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
    ∃ (K : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ → ℝ),
      (∀ x, K x = φ ‖x‖) ∧ ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
      (∀ x, 0 ≤ K x) ∧ (∫ x, K x) = 1 ∧
      Integrable (fun x => ‖fderiv ℝ K x‖) ∧ (∫ x, ‖fderiv ℝ K x‖) ≤ C := by sorry

end OMA.S_mo_247688
