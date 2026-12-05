import Mathlib
/-! # Comparison of Hardy's inequality and Sobolev's inequality
https://mathoverflow.net/questions/151144

For every nonzero test function, distant translations preserve its energy and its positive critical Sobolev term while making its Hardy term arbitrarily small. -/
namespace OMA.S_mo_151144
open MeasureTheory
open scoped ContDiff
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable def energy {d} (f : E d → ℝ) := ∫ x, ‖fderiv ℝ f x‖ ^ 2
noncomputable def sob {d} (f : E d → ℝ) := (∫ x, |f x| ^ ((2 * d : ℝ) / (d - 2))) ^ (((d : ℝ) - 2) / d)
noncomputable def hardy {d} (f : E d → ℝ) := ∫ x, f x ^ 2 / ‖x‖ ^ 2
theorem main : ∀ (d : ℕ), 3 ≤ d → ∀ f : E d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → f ≠ 0 → 0 < sob f ∧ ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ a : E d, R ≤ ‖a‖ → energy (fun x => f (x+a)) = energy f ∧ sob (fun x => f (x+a)) = sob f ∧ hardy (fun x => f (x+a)) < ε := by sorry
end OMA.S_mo_151144
