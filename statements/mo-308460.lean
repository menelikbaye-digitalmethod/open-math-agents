import Mathlib
/-! # Flatness in a neighborhood of a point condition
https://mathoverflow.net/questions/308460

Test the local-to-global implication on the connected plane, already for the
warped Riemannian metrics dx² + a(x)² dy². In these coordinates their Gaussian
curvature is -a''(x)/a(x); in dimension two it determines the full curvature.
-/
namespace OMA.S_mo_308460
open scoped ContDiff
noncomputable def gauss (a : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -deriv (deriv a) p.1 / a p.1

theorem main : ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → (∀ x, 0 < a x) →
    (∃ (p : ℝ × ℝ) (U : Set (ℝ × ℝ)), IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, gauss a q = 0) →
    ∀ q, gauss a q = 0 := by sorry
end OMA.S_mo_308460
