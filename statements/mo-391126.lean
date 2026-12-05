import Mathlib

/-! Source: https://mathoverflow.net/questions/391126 -/

namespace OMA.S_mo_391126

/-- A real derivative can lose its antiderivative under a homeomorphic change of variable. -/
theorem main : ∃ (f F : ℝ → ℝ) (h : ℝ ≃ₜ ℝ), (∀ x, HasDerivAt F (f x) x) ∧
    ¬ ∃ G : ℝ → ℝ, ∀ x, HasDerivAt G (f (h x)) x := by sorry

end OMA.S_mo_391126
