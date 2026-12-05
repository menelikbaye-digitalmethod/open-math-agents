import Mathlib

/-!
# OEIS A279616: numbers x^2 + y^2 + z^2 with x + 2y - 2z a power of four

Source: https://oeis.org/A279616
Credit: Sudharsan Rajendiran

A279616 lists the numbers of the form `x^2 + y^2 + z^2` with `x + 2y - 2z` a power of four
(including `4^0 = 1`), where `x, y, z` are nonnegative integers. The OEIS entry (Zhi-Wei Sun) notes
that part (i) of the conjecture in A279612 implies that any positive integer can be written as the
sum of a square and a term of this sequence. We state that conjectured consequence: every `n ≥ 1`
equals `w^2 + t` with `w ≥ 0` and `t` a term.

Conventions: `x, y, z, w` are natural numbers; `x + 2y - 2z` is computed in `ℤ`.
-/

namespace OMA.S_oeis_a279616

/-- `t` is a term of A279616. -/
def IsTerm (t : ℕ) : Prop :=
  ∃ x y z k : ℕ, t = x ^ 2 + y ^ 2 + z ^ 2 ∧ (x : ℤ) + 2 * y - 2 * z = 4 ^ k

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ w t : ℕ, IsTerm t ∧ n = w ^ 2 + t := by
  sorry

end OMA.S_oeis_a279616
