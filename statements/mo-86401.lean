import Mathlib

/-!
# Nice roots of cubics: the two cosine examples

Source: https://mathoverflow.net/questions/86401
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question lists cubics x^3 - a x + b whose roots are rational expressions of
cosines of rational angles. We formalize the first two examples stated there:
the numbers 2 cos(k pi / 9) for k = 2, 4, 8 are roots of x^3 - 3x + 1, and the
numbers 3 / (2 cos(k pi / 7)) + 2 for k = 2, 4, 8 are roots of x^3 - 21x + 7.
Only these root claims are formalized (not that these are all three roots, and
not the third example x^3 - 19x + 19, nor the classification question itself).
-/

namespace OMA.S_mo_86401

theorem main :
    (∀ k : ℕ, (k = 2 ∨ k = 4 ∨ k = 8) →
      (2 * Real.cos (k * Real.pi / 9)) ^ 3 - 3 * (2 * Real.cos (k * Real.pi / 9)) + 1 = 0) ∧
    (∀ k : ℕ, (k = 2 ∨ k = 4 ∨ k = 8) →
      (3 / (2 * Real.cos (k * Real.pi / 7)) + 2) ^ 3
        - 21 * (3 / (2 * Real.cos (k * Real.pi / 7)) + 2) + 7 = 0) := by
  sorry

end OMA.S_mo_86401
