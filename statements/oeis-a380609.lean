import Mathlib

/-!
# OEIS A380609: primes one step away from the cycle of p -> gpf(2p+1)

Source: https://oeis.org/A380609
Credit: Sudharsan Rajendiran

A380609 lists the primes that are a single step away from a cycle under the mapping
`p -> gpf(2p+1)`, where `gpf` is the greatest prime factor. The entry notes that the cycle that gets
entered consists of the primes of A287865, namely `3 -> 7 -> 5 -> 11 -> 23 -> 47 -> 19 -> 13 -> 3`,
and states the conjecture that under repeated mapping all primes ultimately enter the same cycle.
Since this cycle contains `3`, entering it is the same as eventually reaching `3`, which is what we
state: for every prime `p` some iterate of the map sends `p` to `3`.

Conventions: `gpf n` is the largest element of `Nat.primeFactors n` (taken as `sup id`, which is
the greatest prime factor because `2p + 1 ≥ 5` has at least one prime factor); `f^[k]` is the
`k`-fold iterate (`k = 0` allowed, for `p = 3`).
-/

namespace OMA.S_oeis_a380609

/-- The greatest prime factor of `n` (`0` for `n ≤ 1`). -/
def gpf (n : ℕ) : ℕ := n.primeFactors.sup id

/-- The map `p -> gpf(2p+1)`. -/
def f (p : ℕ) : ℕ := gpf (2 * p + 1)

/-- Conjecture: every prime eventually enters the cycle `3, 7, 5, 11, 23, 47, 19, 13`, i.e.
eventually reaches `3`. -/
theorem main : ∀ p : ℕ, p.Prime → ∃ k : ℕ, f^[k] p = 3 := by
  sorry

end OMA.S_oeis_a380609
