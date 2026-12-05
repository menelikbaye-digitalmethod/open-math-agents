import Mathlib

/-!
# OEIS A079156

The sequence sums end-to-end Manhattan distances for all self-avoiding
n-step walks on the cubic lattice. The entry provides an asymptotic
conjecture for the mean displacement, not an exact formula.
-/

namespace OMA.S_oeis_a079156

def a (n : ℕ) : ℕ := [10, 67, 396, 2201, 11870, 62571, 324896, 1665349, 8457890, 42605267,
  213305636, 1061939193, 5263752278, 25984214383, 127848694424, 627084275649,
  3067923454498, 14972532258455, 72921672167108, 354450760834465,
  17199946077].getD (n - 2) 0

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a079156
