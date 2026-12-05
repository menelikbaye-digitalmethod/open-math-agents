import Mathlib

/-!
# A271775: `n = x^2 + y^2 + z^2 + w^2` with `x >= y >= z <= w` and `x - y` a square

Source: https://oeis.org/A271775
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A271775(n) is the number of ordered ways to write `n` as `x^2 + y^2 + z^2 + w^2`
(`x >= y >= z <= w`) with `x - y` a square, where `w, x, y, z` are nonnegative integers.

Conjecture (Zhi-Wei Sun, Apr 13 2016, first part of (i)): `a(n) > 0` for all `n = 0, 1, 2, ...`,
that is, every natural number has such a representation.

Formalization notes:
* Only the positivity part of (i) is stated; it does not depend on how representations are
  counted.
* The conditions are the written ones (`z` is at most `y` and at most `w`, and `y <= x`). The
  Mathematica program of the entry does not test `z <= w`, so a few listed terms count one
  extra representation (for instance `6 = 2^2 + 1^2 + 1^2 + 0^2`); the statement below uses
  the written conditions, which is the stronger reading. A direct search finds a
  representation for every `n <= 30000`.
-/

namespace OMA.S_oeis_a271775

/-- Every natural number is `x^2 + y^2 + z^2 + w^2` with `x ≥ y ≥ z ≤ w` and `x - y` a square. -/
theorem main :
    ∀ n : ℕ, ∃ x y z w : ℕ,
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ y ≤ x ∧ z ≤ y ∧ z ≤ w ∧ IsSquare (x - y) := by
  sorry

end OMA.S_oeis_a271775
