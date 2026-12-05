import Mathlib

/-!
# OEIS A283204: numbers x^2 + y^2 with x + 2y a square

Source: https://oeis.org/A283204
Credit: Sudharsan Rajendiran

A283204 lists the numbers of the form `x^2 + y^2` with `x` and `y` integers such that `x + 2y` is
a square: 0, 1, 2, 4, 5, 10, 13, ... The entry notes that part (i) of Zhi-Wei Sun's conjecture in
A283170 implies that each `n = 0, 1, 2, ...` can be expressed as the sum of two terms of this
sequence. We state this (conjectured) representation claim.

Conventions: `x, y ∈ ℤ`; `x + 2y` is a square of an integer (`IsSquare` in `ℤ`, hence `≥ 0`).
The two terms may be equal.
-/

namespace OMA.S_oeis_a283204

/-- `m` is a term of A283204. -/
def InSeq (m : ℕ) : Prop := ∃ x y : ℤ, (m : ℤ) = x ^ 2 + y ^ 2 ∧ IsSquare (x + 2 * y)

theorem main : ∀ n : ℕ, ∃ u v : ℕ, InSeq u ∧ InSeq v ∧ n = u + v := by
  sorry

end OMA.S_oeis_a283204
