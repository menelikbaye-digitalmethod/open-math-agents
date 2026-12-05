import Mathlib

/-!
# Real zeros of (x^2-1)^2 + (y^2-1)^2
The question notes that an irreducible polynomial can have a reducible set of real zeros,
with the example p = (x^2 - 1)^2 + (y^2 - 1)^2. This statement formalizes the explicit claim
about this example that its real zero set is exactly the four points (+-1, +-1), a finite set
with more than one point and hence a reducible real algebraic set. The irreducibility of p over
the reals and the general question (a simple sufficient criterion) are not formalized.

Source: https://mathoverflow.net/questions/137659

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_137659

theorem main :
    {q : ℝ × ℝ | (q.1 ^ 2 - 1) ^ 2 + (q.2 ^ 2 - 1) ^ 2 = 0} =
      {(1, 1), (1, -1), (-1, 1), (-1, -1)} := by
  sorry

end OMA.S_mo_137659
