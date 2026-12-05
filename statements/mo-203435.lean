import Mathlib

/-!
# Infinitely many solutions of x^2 = 4 + 8 y^2 + 13 z^2
The question remarks that it is easy to find infinitely many integer solutions of
x^2 = 4 + 8 y^2 + 13 z^2 by setting y = z and using Pell's equation. Formalizes
exactly that remark: there are infinitely many triples of positive natural numbers
(x, y, z) with y = z satisfying the equation. This does not address the asked-for
parametrization of all solutions.

Source: https://mathoverflow.net/questions/203435
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_203435

theorem main : Set.Infinite {p : ℕ × ℕ × ℕ | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 = p.2.2 ∧
    p.1 ^ 2 = 4 + 8 * p.2.1 ^ 2 + 13 * p.2.2 ^ 2} := by sorry

end OMA.S_mo_203435
