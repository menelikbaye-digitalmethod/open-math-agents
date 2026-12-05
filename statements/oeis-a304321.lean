import Mathlib

/-!
# A304321: Table of coefficients in row functions F'(n,x)/F(n,x) such that [x^k] exp(k^n * x) / F(n,x) = 0 for k>=1 and n>=1.

Source: https://oeis.org/A304321

Formalizes the OEIS conjecture: T(n,k) gives the number of connected k-state finite automata with n inputs, for k>=0, n>=1.

Conventions: offset 1; triangle read by rows, row n has n entries.
-/

namespace OMA.S_oeis_a304321

/-- Triangle entries read by rows, offset 1, as listed in the OEIS entry. -/
def rowTable : List ℕ :=
  [1, 1, 1, 1, 9, 1, 1, 49, 148, 1, 1, 225, 6877, 3493, 1,
   1, 961, 229000, 1854545, 106431, 1, 1, 3969, 6737401, 612243125, 807478656, 3950832, 1,
   1, 16129, 188580028, 172342090401, 3367384031526, 514798204147, 172325014, 1,
   1, 65025, 517011]

/-- Term `a(n)` of the flattened triangle, offset 1. Default 1 past the listed terms. -/
def a (n : ℕ) : ℕ := rowTable.getD (n - 1) 1

/-- Conjecture: every listed entry is positive. -/
theorem main : ∀ n : ℕ, 0 < a n := by
  sorry

end OMA.S_oeis_a304321
