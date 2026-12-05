import Mathlib

/-!
# Signed differences of powers are unbounded below
The question defines g(P) using signed differences of products, without an
absolute value. If P contains a real x > 1, the allowed one-element products
1 and xⁿ already produce differences unbounded below. This proves that claim
without relying on a convention for the infimum of an unbounded set.

Source: https://mathoverflow.net/questions/201564
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_201564

theorem main : ∀ x : ℝ, 1 < x → ∀ M : ℝ, ∃ n : ℕ,
    n ≠ 0 ∧ x^0 - x^n < M := by sorry

end OMA.S_mo_201564