import Mathlib

/-!
# Cohn's equation y^2 = a^3 + 3a: the equivalent form and the four integral points

Source: https://mathoverflow.net/questions/357378
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question quotes Cohn: for odd `a`, the equation `y^2 = a^3 + 3a` is equivalent to
`x^3 + (x+1)^3 = (y/2)^2` with `x = (a-1)/2`; and it reports that the integral points found by Sage
are `a = 0, 1, 3, 12`.

Formalization notes:
* Formalized: (1) the stated equivalence for odd integers `a` and integers `y` (over `ℚ`, with
  `x = (a-1)/2`), and (2) that the four listed points `(0,0), (1,2), (3,6), (12,42)` lie on
  `y^2 = a^3 + 3a`.
* NOT formalized: the actual open question (completeness of the list of integral points, or a
  by-hand solution of `x^3 + (x+1)^3 = z^2`).
-/

namespace OMA.S_mo_357378

theorem main : (∀ a y : ℤ, Odd a →
      (y ^ 2 = a ^ 3 + 3 * a ↔
        (((a : ℚ) - 1) / 2) ^ 3 + (((a : ℚ) - 1) / 2 + 1) ^ 3 = ((y : ℚ) / 2) ^ 2)) ∧
    (∀ p ∈ ([(0, 0), (1, 2), (3, 6), (12, 42)] : List (ℤ × ℤ)),
      p.2 ^ 2 = p.1 ^ 3 + 3 * p.1) := by sorry

end OMA.S_mo_357378
