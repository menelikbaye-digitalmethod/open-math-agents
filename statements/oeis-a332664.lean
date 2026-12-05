import Mathlib

/-!
# OEIS A332664: integers not a sum of 2 squares, a 5th power and an n-th power

Source: https://oeis.org/A332664
Credit: Sudharsan Rajendiran

A332664(n) is the number of nonnegative integers that are not the sum of {2 squares, a
nonnegative 5th power, and a nonnegative n-th power} (offset 2). `a(2) = 0` is a theorem of
Zhi-Wei Sun (A273915); all terms beyond `a(2)` are conjectures, checked by the author (XU Pingya,
Feb 2020) up to `4*10^9`. We state the conjectured values for `3 <= n <= 9`:
`a(3) = 2, a(4) = 14, a(5) = 115, a(6) = 116, a(7) = 109, a(8) = 245, a(9) = 381`
(for these `n` we confirmed the counts below `3*10^6`, the largest exception being 606239; the
later data terms are not included).

Conventions: `NotRep n` is the set of `m : ℕ` with no `x, y, z, w : ℕ` such that
`m = x^2 + y^2 + z^5 + w^n` (squares of integers are squares of naturals). The claim
`Set.ncard (NotRep n) = c` also asserts that the set is finite (the `ncard` of an infinite set is
0 and all values here are positive).
-/

namespace OMA.S_oeis_a332664

/-- The nonnegative integers that are not a sum of two squares, a 5th power and an `n`-th power. -/
def NotRep (n : ℕ) : Set ℕ := {m | ¬ ∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 5 + w ^ n}

theorem main :
    Set.ncard (NotRep 3) = 2 ∧ Set.ncard (NotRep 4) = 14 ∧ Set.ncard (NotRep 5) = 115 ∧
    Set.ncard (NotRep 6) = 116 ∧ Set.ncard (NotRep 7) = 109 ∧ Set.ncard (NotRep 8) = 245 ∧
    Set.ncard (NotRep 9) = 381 := by
  sorry

end OMA.S_oeis_a332664
