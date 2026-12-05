import Mathlib

namespace OMA.S_oeis_a365397

open scoped BigOperators

/-- Sum of the positive divisors of `n`, namely A000203. -/
def sumOfDivisors (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d

/-- A365398: the largest size of a subset of `{1, …, n}` on which the
sum-of-divisors function is nondecreasing in the usual order. -/
noncomputable def longestMonotone (n : ℕ) : ℕ :=
  sSup {k | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧
    MonotoneOn sumOfDivisors (A : Set ℕ) ∧ A.card = k}

/-- The question of an analogue of the totient offset is expressed as
eventual constancy of the excess over the prime-counting function.
Sources: https://oeis.org/A365397 and https://oeis.org/A365398 -/
theorem main :
    ∃ (c N : ℕ), ∀ n : ℕ, N ≤ n →
      longestMonotone n = Nat.primeCounting n + c := by
  sorry

end OMA.S_oeis_a365397
