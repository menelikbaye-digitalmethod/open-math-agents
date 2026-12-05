import Mathlib

/-!
# OEIS A240136: Prime numbers in the Antikythera mechanism.

Source: https://oeis.org/A240136

The sum of the four listed terms is 422.
-/

namespace OMA.S_oeis_a240136

/-- The terms of A240136 (offset 1). -/
def a240136 (n : ℕ) : ℕ := [19, 53, 127, 223].getD (n - 1) 0

theorem main : ∑ n ∈ Finset.Icc 1 4, a240136 n = 422 := by
  sorry

end OMA.S_oeis_a240136
