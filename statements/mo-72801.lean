import Mathlib

/-!
# Eigenvectors of a two-point interpolation matrix

For k = 2 in the corrected matrix in the question, the all-ones vector is
an eigenvector with eigenvalue 1. The nonzero vector (x₁-y₁,x₂-y₂) is an
eigenvector with eigenvalue (y₁-y₂)/(x₁-x₂), assuming x₁ ≠ x₂ and x₁ ≠ y₁.
The coordinates are written out explicitly over the rational numbers.

Source: https://mathoverflow.net/questions/72801
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_72801

theorem main : ∀ x₁ x₂ y₁ y₂ : ℚ, x₁ ≠ x₂ → x₁ ≠ y₁ →
    (y₁-x₂)/(x₁-x₂) + (y₁-x₁)/(x₂-x₁) = 1 ∧
    (y₂-x₂)/(x₁-x₂) + (y₂-x₁)/(x₂-x₁) = 1 ∧
    (y₁-x₂)/(x₁-x₂)*(x₁-y₁) + (y₁-x₁)/(x₂-x₁)*(x₂-y₂) =
      (y₁-y₂)/(x₁-x₂)*(x₁-y₁) ∧
    (y₂-x₂)/(x₁-x₂)*(x₁-y₁) + (y₂-x₁)/(x₂-x₁)*(x₂-y₂) =
      (y₁-y₂)/(x₁-x₂)*(x₂-y₂) ∧ x₁-y₁ ≠ 0 := by sorry

end OMA.S_mo_72801