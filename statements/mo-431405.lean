import Mathlib

/-!
# Rational solutions of Catalan's equation x^a - y^b = 1: the solutions named in the question

The question notes that over the rationals, for exponents `a, b > 1` with `(a, b) ≠ (2, 2)`, the
equation `x^a - y^b = 1` has the solutions with `x * y = 0`, and, for `(a, b) = (2, 3)`, the
solutions `(x, y) = (±3, 2)`. It asks whether there are any other known rational solutions and what
is known about the other exponent pairs.

Formalized here: only the solutions the question itself names, namely `(±3, 2)` for `(a, b) = (2, 3)`
and the two families with `x * y = 0` (`x = 1, y = 0` for all exponents, and `x = 0, y = -1` for
odd `b`). The classification of all rational solutions and the other exponent pairs are not
formalized.

Source: https://mathoverflow.net/questions/431405
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_431405

theorem main :
    ((3 : ℚ) ^ 2 - (2 : ℚ) ^ 3 = 1 ∧ (-3 : ℚ) ^ 2 - (2 : ℚ) ^ 3 = 1) ∧
    (∀ a b : ℕ, 1 < a → 1 < b → (1 : ℚ) ^ a - (0 : ℚ) ^ b = 1) ∧
    (∀ a b : ℕ, 1 < a → 1 < b → Odd b → (0 : ℚ) ^ a - (-1 : ℚ) ^ b = 1) := by sorry

end OMA.S_mo_431405
