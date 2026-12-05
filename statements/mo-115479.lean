import Mathlib

/-!
# Detecting dependence of two binary vectors

For n = 2 in the question, any two distinct vectors in {-1,1}² that have
an integer linear dependence are opposite. Consequently the single
coefficient vector (1,1) detects every dependence in this case.

Source: https://mathoverflow.net/questions/115479
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_115479

theorem main : ∀ a b c d k l : ℤ,
    (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
    (c = 1 ∨ c = -1) → (d = 1 ∨ d = -1) →
    (a ≠ c ∨ b ≠ d) → (k ≠ 0 ∨ l ≠ 0) →
    k * a + l * c = 0 → k * b + l * d = 0 →
    a + c = 0 ∧ b + d = 0 := by sorry

end OMA.S_mo_115479