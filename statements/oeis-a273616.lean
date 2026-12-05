import Mathlib

/-!
# OEIS A273616: Four squares x^2 + y^2 + z^2 + w^2 with (3x^2 + 13y^2) z a square

Source: https://oeis.org/A273616
Credit: Sudharsan Rajendiran

A273616(n) is the number of ordered ways to write `n` as `x^2 + y^2 + z^2 + w^2` with
`(3x^2 + 13y^2) z` a square, where `x, y, z, w` are nonnegative integers. Zhi-Wei Sun conjectured
(see arXiv:1604.06723) that for each ordered pair `(a, b) = (3, 13), (5, 11), (15, 57), (15, 165),
(138, 150)`, any natural number can be written as `x^2 + y^2 + z^2 + w^2` with `(a x^2 + b y^2) z`
a square, where `x, y, z, w` are nonnegative integers. For `(a, b) = (3, 13)` this says A273616(n) > 0.

Conventions: the five pairs are the list `pairs`; squares are squares of natural numbers
(`IsSquare` on `ℕ`, including `0`).
-/

namespace OMA.S_oeis_a273616

/-- The five pairs `(a, b)` of the conjecture. -/
def pairs : List (ℕ × ℕ) := [(3, 13), (5, 11), (15, 57), (15, 165), (138, 150)]

theorem main : ∀ p ∈ pairs, ∀ n : ℕ, ∃ x y z w : ℕ,
    n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z) := by
  sorry

end OMA.S_oeis_a273616
