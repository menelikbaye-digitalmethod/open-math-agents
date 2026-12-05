import Mathlib

/-!
# Two positive scalar operators with a prescribed Gram matrix

For n = 2 and one-dimensional operators in the question, positive
semidefinite operators are nonnegative real scalars. A symmetric 2×2 Gram
matrix with entries c₁₁,c₁₂,c₂₂ is realizable exactly when those entries
are nonnegative and c₁₂² = c₁₁c₂₂.

Source: https://mathoverflow.net/questions/68354
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_68354

theorem main : ∀ c₁₁ c₁₂ c₂₂ : ℝ,
    (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 = c₁₁ ∧ a * b = c₁₂ ∧ b ^ 2 = c₂₂) ↔
    0 ≤ c₁₁ ∧ 0 ≤ c₁₂ ∧ 0 ≤ c₂₂ ∧ c₁₂ ^ 2 = c₁₁ * c₂₂ := by sorry

end OMA.S_mo_68354