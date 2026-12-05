import Mathlib

namespace OMA.S_mo_258712

/-- MathOverflow 258712, "A Sobolev type inequality"
https://mathoverflow.net/questions/258712

Does there exist `C > 0` such that for every `w ∈ C_c^∞(ℝ²)`
`∫ |∇w|² + ∫ w² / (1 + |x|²) ≥ C (∫ w⁶)^{1/3}` ?
`main` states that such a constant exists (`|∇w(x)|` is the norm of the derivative `fderiv ℝ w x`). -/
theorem main : ∃ C : ℝ, 0 < C ∧ ∀ w : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ (⊤ : ℕ∞) w →
    HasCompactSupport w →
      C * (∫ x, w x ^ 6) ^ (1 / 3 : ℝ) ≤ (∫ x, ‖fderiv ℝ w x‖ ^ 2) + ∫ x, w x ^ 2 / (1 + ‖x‖ ^ 2) := by
  sorry

end OMA.S_mo_258712
