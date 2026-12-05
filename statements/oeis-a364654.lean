import Mathlib

/-!
# OEIS A364654: numbers which are the sum or difference of two seventh powers

Source: https://oeis.org/A364654
Credit: Sudharsan Rajendiran

A364654 lists the nonnegative integers which are the sum or difference of two seventh powers:
`0, 1, 2, 127, 128, 129, 256, ...`. The OEIS entry notes that Don Zagier's conjecture that the
polynomial `x^7 + 3y^7` is injective on rational numbers is equivalent to the non-existence of any
term in this sequence that is exactly 3 times another term. We state this conjecture in the
sequence form: no term is 3 times another term.

Conventions: since `(-y)^7 = -y^7`, a nonnegative integer `m` is a sum or difference of two seventh
powers iff `m = x^7 + y^7` for some integers `x, y`. The term `0` satisfies `0 = 3 * 0`, but that is
the same term, so the conjecture is stated for terms `t > 0` (then `3t ≠ t` is another term).
-/

namespace OMA.S_oeis_a364654

/-- `m` is a term of A364654: `m` is the sum or difference of two seventh powers. -/
def IsTerm (m : ℕ) : Prop := ∃ x y : ℤ, (m : ℤ) = x ^ 7 + y ^ 7

theorem main : ∀ s t : ℕ, IsTerm s → IsTerm t → 0 < t → s ≠ 3 * t := by
  sorry

end OMA.S_oeis_a364654
