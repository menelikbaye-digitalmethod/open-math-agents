import Mathlib

/-!
# A259645: Numbers m such that m^2 + 1, 3*m - 1 and m^2 + m + 41 are all prime.

Source: https://oeis.org/A259645
Credit: @chmillera-hub

The entry records that this sequence is infinite if the generalized Dickson conjecture holds.
The statement below is that infinitude.

The first terms are `1` (giving the primes 2, 2, 43) and `2` (giving the primes 5, 5, 47).
-/

namespace OMA.S_oeis_a259645

/-- There are infinitely many `m` such that `m ^ 2 + 1`, `3 * m - 1` and `m ^ 2 + m + 41` are
all prime. -/
theorem main : {m : ℕ | (m ^ 2 + 1).Prime ∧ (3 * m - 1).Prime ∧
    (m ^ 2 + m + 41).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a259645
