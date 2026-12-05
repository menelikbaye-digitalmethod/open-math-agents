import Mathlib

/-!
# Normalizing a positive semidefinite 2×2 matrix

For a symmetric matrix [[a,b],[b,c]] with positive diagonal and
b² ≤ ac, the diagonal normalization in the question has off-diagonal
entry ρ = b/(√a√c). This entry lies in [-1,1], and the normalized matrix
has nonnegative determinant 1-ρ². The theorem addresses the 2×2 algebraic
normalization, not the measure sought in the question.

Source: https://mathoverflow.net/questions/83084
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_83084

theorem main : ∀ a b c : ℝ, 0 < a → 0 < c → b ^ 2 ≤ a * c →
    |b / (Real.sqrt a * Real.sqrt c)| ≤ 1 ∧
    0 ≤ 1 - (b / (Real.sqrt a * Real.sqrt c)) ^ 2 := by sorry

end OMA.S_mo_83084