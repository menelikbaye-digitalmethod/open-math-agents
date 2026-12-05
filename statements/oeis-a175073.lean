import Mathlib

/-!
# A175073: Primes q with result 1 under iterations of {r mod (max prime p < r)} starting at r = q.

Source: https://oeis.org/A175073

Conjecture (from the entry): "Conjecture: under this iteration procedure, all primes
eventually will yield either a 2 or a 1. If a 2 results, all subsequent terms are zeros;
if a 1 results, all subsequent terms are -1s. The conjecture is true for the first
2 million primes." - Harvey P. Dale, Jan 17 2014

Formalization notes.
* `prevPrime r` is the largest prime p < r, i.e. the largest prime p ≤ r - 1, written as
  `Nat.findGreatest Nat.Prime (r - 1)`; it is a genuine prime whenever r ≥ 3.
* `step r = r mod prevPrime r` for r ≥ 3, the iteration of the entry. For r < 3 there is no
  prime below r to reduce by (the entry's continuation by 0s or -1s after reaching 2 or 1
  is a separate convention); we let `step` fix such r. This choice is irrelevant to the
  conjecture, which only asks that the trajectory reaches 1 or 2, and every value visited
  before that is at least 3.
* The conjecture: for every prime q there is k with `step^[k] q` equal to 1 or 2
  (for q = 2 this holds with k = 0).
-/

namespace OMA.S_oeis_a175073

/-- The largest prime p < r (meaningful for r ≥ 3). -/
def prevPrime (r : ℕ) : ℕ := Nat.findGreatest Nat.Prime (r - 1)

/-- One step of the iteration r ↦ r mod (max prime p < r). -/
def step (r : ℕ) : ℕ := if 3 ≤ r then r % prevPrime r else r

theorem main : ∀ q : ℕ, q.Prime → ∃ k : ℕ, step^[k] q = 1 ∨ step^[k] q = 2 := by
  sorry

end OMA.S_oeis_a175073
