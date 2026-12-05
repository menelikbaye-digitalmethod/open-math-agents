import Mathlib

/-!
# OEIS A281980: numbers x^4 + y^2 with x^2 + 24y a square

Source: https://oeis.org/A281980
Credit: Sudharsan Rajendiran

A281980 lists the numbers of the form `x^4 + y^2` with `x^2 + 24y` a square, where `x` and `y` are
nonnegative integers. The OEIS entry (Zhi-Wei Sun) notes that the conjecture in A281976 implies that
any nonnegative integer can be written as the sum of two squares and a term of this sequence. We
state that conjectured consequence: every `n ≥ 0` equals `a^2 + b^2 + x^4 + y^2` for some
nonnegative integers `a, b, x, y` with `x^2 + 24y` a perfect square.

Conventions: all variables range over `ℕ`; a perfect square is `IsSquare`.
-/

namespace OMA.S_oeis_a281980

/-- `t` is a term of A281980. -/
def IsTerm (t : ℕ) : Prop := ∃ x y : ℕ, t = x ^ 4 + y ^ 2 ∧ IsSquare (x ^ 2 + 24 * y)

theorem main : ∀ n : ℕ, ∃ a b t : ℕ, IsTerm t ∧ n = a ^ 2 + b ^ 2 + t := by
  sorry

end OMA.S_oeis_a281980
