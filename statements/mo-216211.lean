import Mathlib

/-!
# Feasibility of a two-coordinate constrained simplex

For n = 2 in the question, the constrained simplex is nonempty exactly when
max(a₁, 1 - b₂) ≤ min(b₁, 1 - a₂). This gives an exact feasibility criterion
for the special case and identifies when the region has no points.

Source: https://mathoverflow.net/questions/216211
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_216211

theorem main : ∀ a₁ a₂ b₁ b₂ : ℝ,
    (∃ x₁ x₂ : ℝ, x₁ + x₂ = 1 ∧ a₁ ≤ x₁ ∧ x₁ ≤ b₁ ∧
      a₂ ≤ x₂ ∧ x₂ ≤ b₂) ↔
    max a₁ (1 - b₂) ≤ min b₁ (1 - a₂) := by sorry

end OMA.S_mo_216211