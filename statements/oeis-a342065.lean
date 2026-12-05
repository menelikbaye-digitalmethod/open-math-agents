import Mathlib

/-!
# A342065: Primes p such that p^9 - 1 has 16 divisors.

Source: https://oeis.org/A342065
Credit: @chmillera-hub

The entry records the conjecture that this sequence is infinite.

The sequence is the set of primes `p` for which `p ^ 9 - 1` has exactly `16` positive divisors.
The number of divisors of `m` is `m.divisors.card` in Mathlib. For a prime `p` the number
`p ^ 9 - 1` is positive, so the natural number subtraction is the ordinary difference. The
first terms are `383, 12227, 44519`.
-/

namespace OMA.S_oeis_a342065

/-- There are infinitely many primes `p` such that `p ^ 9 - 1` has exactly `16` divisors. -/
theorem main : {p : ℕ | p.Prime ∧ (p ^ 9 - 1).divisors.card = 16}.Infinite := by
  sorry

end OMA.S_oeis_a342065
