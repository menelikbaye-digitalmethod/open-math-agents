import Mathlib

/-!
# A lower bound for an integral inequality constant

Testing the inequality in the question on the continuous function f = 1
shows that any admissible constant C must be at least 1. This is a necessary
bound and does not assert that 1 is the optimal constant.

Source: https://mathoverflow.net/questions/364141
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_364141

theorem main : ∀ C : ℝ,
    4 * (∫ ρ : ℝ in 0..1, (∫ r : ℝ in 0..ρ, r) ^ 2 / ρ) +
      (∫ r : ℝ in 0..1, r) ^ 2 ≤ C * (∫ r : ℝ in 0..1, r) → 1 ≤ C := by sorry

end OMA.S_mo_364141