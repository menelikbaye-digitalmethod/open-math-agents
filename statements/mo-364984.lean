import Mathlib

/-!
# The three-people system from Liber Abaci as a fixed-point problem

The question rewrites Leonardo of Pisa's three-people money-sharing problem as the fixed-point system
`x = 5/6 x + 7/18 y + 4/9 z`, `y = 1/6 x + 5/9 y + 5/18 z`, `z = 1/18 y + 5/18 z`, and states that
`(33, 13, 1)` is a solution, "as is any multiple".

This formalizes exactly that: over the rationals, `(x, y, z)` solves the system if and only if it is a
rational multiple of `(33, 13, 1)` (so `(33, 13, 1)` is a solution, every multiple is one, and these are
all solutions). The question's actual subject, the Engel-style rounding iteration for finding such
a solution, is NOT formalized.

Source: https://mathoverflow.net/questions/364984

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_364984

theorem main : ∀ x y z : ℚ,
    (x = 5 / 6 * x + 7 / 18 * y + 4 / 9 * z ∧ y = 1 / 6 * x + 5 / 9 * y + 5 / 18 * z ∧
      z = 1 / 18 * y + 5 / 18 * z) ↔
    ∃ t : ℚ, x = 33 * t ∧ y = 13 * t ∧ z = t := by sorry

end OMA.S_mo_364984
