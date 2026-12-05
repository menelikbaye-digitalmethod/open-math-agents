import Mathlib

/-!
# A274507: Primes one more than the sum over a pair of prime numbers that differ by 8.

Source: https://oeis.org/A274507
Credit: @chmillera-hub

The entry records that this sequence is infinite under the conjecture of Dickson. The statement
below is that infinitude.

The first terms are `19 = 5 + 13 + 1` and `31 = 11 + 19 + 1`.
-/

namespace OMA.S_oeis_a274507

/-- There are infinitely many primes `p` such that `p = q + (q + 8) + 1` for some `q` with `q`
and `q + 8` both prime. -/
theorem main : {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ (q + 8).Prime ∧
    p = q + (q + 8) + 1}.Infinite := by
  sorry

end OMA.S_oeis_a274507
