import Mathlib

/-!
# MathOverflow 160467: the determinant identity and the recurrence-value motivation

Source: https://mathoverflow.net/questions/160467
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For a quadratic with roots alpha, beta the question displays the identity
alpha^i beta^j - alpha^j beta^i + beta^i - beta^j + alpha^j - alpha^i =
det [[alpha^i - 1, beta^i - 1], [alpha^j - 1, beta^j - 1]],
and says that the nonvanishing of this quantity is equivalent to: the linear recurrence sequence
u_k = c1 alpha^k + c2 beta^k does not attain any value more than twice unless it is zero.
This file formalizes, for nonzero complex alpha, beta and nonzero integers i != j, (a) the
displayed identity and (b) its vanishing being equivalent to the existence of (c1, c2) != (0, 0)
with u_i = u_j = u_0 (a nonzero sequence attaining the value u_0 at the three indices 0, i, j).
The question's open problem (a condition on alpha, beta; decidability) is not formalized.
-/

namespace OMA.S_mo_160467

theorem main : ∀ (α β : ℂ) (i j : ℤ), α ≠ 0 → β ≠ 0 → i ≠ 0 → j ≠ 0 → i ≠ j →
    (α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i =
      (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1)) ∧
    (α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i = 0 ↔
      ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
        c₁ * α ^ i + c₂ * β ^ i = c₁ + c₂ ∧ c₁ * α ^ j + c₂ * β ^ j = c₁ + c₂) := by sorry

end OMA.S_mo_160467
