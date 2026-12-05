import Mathlib

/-!
# A121510: conjectured complete list of cycle lengths for the 3x+1 problem

Source: https://oeis.org/A121510
Credit: @jarrettbranch

A121510 is the *Conjectured to be complete list of cycle lengths for 3x+1 (or Collatz) problem*:
`1, 2, 3, 5, 18`. The entry explains: *The sequence counts cycles over the domain of all integer
values: (0), (-1, -2), (4, 2, 1), (-5, -14, -7, -20, -10), and (-17, -50, ..., -34); the
generalized cycle conjecture asserts that these are the only such cycles.*

Conventions:
* The `3x+1` map on `ℤ` is `x ↦ x / 2` for even `x` and `x ↦ 3x + 1` for odd `x`.
* A cycle length is the minimal period `Function.minimalPeriod` of a periodic point
  (`Function.periodicPts`). `main` states that the set of cycle lengths that occur is exactly
  `{1, 2, 3, 5, 18}`, i.e. that the list is complete.
-/

namespace OMA.S_oeis_a121510

/-- The `3x+1` map on the integers. -/
def collatz (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- OEIS A121510 conjecture: the cycle lengths of the `3x+1` map on `ℤ` are exactly
`1, 2, 3, 5, 18`. -/
theorem main : {k : ℕ | ∃ x ∈ Function.periodicPts collatz, Function.minimalPeriod collatz x = k} =
    {1, 2, 3, 5, 18} := by
  sorry

end OMA.S_oeis_a121510
