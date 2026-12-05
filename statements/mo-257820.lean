import Mathlib
/-! # Stochastic approximation in two dimensions
https://mathoverflow.net/questions/257820 -/
namespace OMA.S_mo_257820
open MeasureTheory
abbrev E := EuclideanSpace ℝ (Fin 2)
/-- Moment form: for the specified Gaussian marginals the sum of their second moments is ‖x‖²+2. No independence assumption is needed. -/
theorem main : ∃ (a : ℕ → ℝ) (f : E → ℝ) (V : ℝ), (∀ n, 0 < a n) ∧ ¬ Summable a ∧ Summable (fun n => a n ^ 2) ∧ ContDiff ℝ 2 f ∧ (∀ x, 0 ≤ f x) ∧ (∀ ε : ℝ, 0 < ε → ∃ c > (0:ℝ), ∀ x : E, ε ≤ ‖x‖ → fderiv ℝ f x (-x) ≤ -c) ∧ (∀ ε : ℝ, 0 < ε → ∃ c > (0:ℝ), ∀ x : E, ε ≤ ‖x‖ → c ≤ |f x - f 0|) ∧ ∀ (μ : Measure E) [IsProbabilityMeasure μ] (x : E), Integrable (fun y : E => ‖y‖^2) μ → (∫ y : E, ‖y‖^2 ∂μ) = ‖x‖^2 + 2 → ∀ t : ℝ, Integrable (fun y => f (x+t • y) - f x - t * fderiv ℝ f x y) μ ∧ ∫ y, (f (x + t • y) - f x - t * fderiv ℝ f x y) ∂μ ≤ t^2 / 2 * V := by sorry
end OMA.S_mo_257820
