import Mathlib

/-!
# A104230: squares as sums of at most three primes

Source: https://oeis.org/A104230

The sequence records the minimum number of primes needed to sum to `n^2`.
Its Goldbach-conjecture comment states, in particular, that this number is
never greater than `3`.  The theorem below states the equivalent existence
of a finite set of at most three primes with the required sum.
-/

namespace OMA.S_oeis_a104230

/-- Every square `n^2`, for `n >= 2`, is a sum of at most three primes. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ s : Finset ℕ,
      s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ (∑ p ∈ s, p) = n ^ 2 := by
  sorry

end OMA.S_oeis_a104230
