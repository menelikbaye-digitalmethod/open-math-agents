import Mathlib

/-!
# OEIS A278560: Numbers x^2 + y^2 + z^2 with x + 3y + 5z a square

Source: https://oeis.org/A278560
Credit: Sudharsan Rajendiran

A278560 lists the numbers of the form `x^2 + y^2 + z^2` with `x + 3y + 5z` a square, where
`x, y, z` are nonnegative integers (data 0, 1, 2, 3, 8, 9, 10, 13, ...). The sequence is motivated by
Zhi-Wei Sun's 1-3-5-Conjecture (Nov 2016, see arXiv:1604.06723): any nonnegative integer can be
expressed as the sum of a square and a term of this sequence.

Conventions: `IsTerm m` says that `m` is a term of A278560 (membership in the sequence; the order of
listing is irrelevant for the conjecture). The squares involved are squares of natural numbers
(`IsSquare` on `ℕ`, including `0`).
-/

namespace OMA.S_oeis_a278560

/-- `m` is a term of A278560: `m = x^2 + y^2 + z^2` with `x, y, z : ℕ` and `x + 3y + 5z` a square. -/
def IsTerm (m : ℕ) : Prop :=
  ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x + 3 * y + 5 * z)

theorem main : ∀ n : ℕ, ∃ w m : ℕ, IsTerm m ∧ n = w ^ 2 + m := by
  sorry

end OMA.S_oeis_a278560
