import Mathlib

namespace OMA.S_mo_372057

/-- MathOverflow 372057, "Prove integral inequality for divergence-free vector fields"
https://mathoverflow.net/questions/372057

Let `u : ℝⁿ → ℝⁿ` be a divergence-free vector field. Does
`(∫ |u|²)² ≤ C (∫ |u|² |x|²) (∫ |∇u|²)` hold?
`main` states the affirmative answer for smooth compactly supported divergence-free fields, with a
constant `C` depending only on `n` (`|∇u(x)|` is the operator norm of the derivative `fderiv ℝ u x`,
and the divergence is `∑ i, ∂ᵢ uᵢ`). -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
    (∀ x, ∑ i, fderiv ℝ u x (EuclideanSpace.single i 1) i = 0) →
    (∫ x, ‖u x‖ ^ 2) ^ 2 ≤ C * (∫ x, ‖u x‖ ^ 2 * ‖x‖ ^ 2) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  sorry

end OMA.S_mo_372057
