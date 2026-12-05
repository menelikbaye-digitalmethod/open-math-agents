import Mathlib

/-!
# OEIS A307213: cycling through sets of sizes 3, 4, 5, ... until a prime is reached

Source: https://oeis.org/A307213
Credit: Sudharsan Rajendiran

A307213 divides the natural numbers into sets of successive sizes 3, 4, 5, 6, 7, ..., starting
with {1,2,3}, and cycles through each set until a prime is reached, then jumps into the next set.
If a set does not contain a prime the sequence goes into an infinite loop; the OEIS entry states
that it is conjectured that this does not happen. We state this conjecture: every one of the sets
contains a prime.

Conventions: the sets are indexed from `j = 0`; set `j` has `j + 3` elements and consists of the
consecutive integers `start j, ..., start j + j + 2`, where `start j = 1 + Σ_{i<j} (i + 3)`. (These are
the intervals `[(m^2+3m-2)/2, m(m+5)/2]` with `m = j + 1`, as noted by Wolfdieter Lang in the entry.)
-/

namespace OMA.S_oeis_a307213

/-- The first element of the `j`-th set (0-indexed); the sets have sizes 3, 4, 5, ... -/
def start (j : ℕ) : ℕ := 1 + ∑ i ∈ Finset.range j, (i + 3)

theorem main :
    ∀ j : ℕ, ∃ p : ℕ, p.Prime ∧ start j ≤ p ∧ p < start j + (j + 3) := by
  sorry

end OMA.S_oeis_a307213
