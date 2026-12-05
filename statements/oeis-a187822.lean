import Mathlib

/-!
# OEIS A187822: smallest k whose divisor partial sums contain exactly n primes

Source: https://oeis.org/A187822
Credit: Sudharsan Rajendiran

A187822(n), for `n ≥ 0`, is the smallest `k` such that the partial sums of the divisors of `k`
(taken in increasing order) contain exactly `n` primes; the data begin 1, 2, 4, 16, 64, 140, 440.
The entry states: it appears that a(n) is even for `n > 0` and nonsquarefree for `n > 1`. We state
these two conjectures for every `n` for which a(n) exists (as the least element of the set below).
The further conjecture in the entry, that infinitely many terms are squares, is not stated here.

Conventions: the partial sum ending at the divisor `d` of `k` is the sum of the divisors `e ≤ d`
of `k`; since the partial sums are strictly increasing, the number of primes among them is the
number of divisors `d` of `k` whose partial sum is prime.
-/

namespace OMA.S_oeis_a187822

/-- The number of primes among the partial sums of the divisors of `k` in increasing order. -/
def primeCount (k : ℕ) : ℕ :=
  (k.divisors.filter fun d => (∑ e ∈ k.divisors.filter (· ≤ d), e).Prime).card

theorem main :
    ∀ n k : ℕ, IsLeast {m : ℕ | 0 < m ∧ primeCount m = n} k →
      (0 < n → Even k) ∧ (1 < n → ¬ Squarefree k) := by
  sorry

end OMA.S_oeis_a187822
