import Mathlib

/-!
# OEIS A241786: every length of an initial run of even exponents occurs in some (2k)!

Source: https://oeis.org/A241786
Credit: Sudharsan Rajendiran

A241786(n) is the smallest `k` such that the number of the first even exponents in the prime power
factorization of `(2k)!` is `n`, or `0` if there is no such `k` (offset 0; the data `1, 6, 3, 5, 10,
...` use `k ≥ 1`). The entry states two conjectures: 1) all `a(n) > 0`; 2) `a(2n+1) > a(2n)`. The
entry notes that conjecture 2) is wrong (`a(24) = 7278558 ≥ a(25) = 3668406`), so we state only
conjecture 1): for every `n ≥ 0` there is a `k ≥ 1` such that exactly the first `n` primes dividing
`(2k)!` (in increasing order) have even exponent, the next one having odd exponent.

Conventions: `nbev m` is the length of the longest initial segment of the increasing list of
distinct prime factors of `m` (`(Nat.primeFactorsList m).dedup`, which is sorted) consisting of
primes `p` whose exponent `Nat.factorization m p` is even, as in the PARI program of the entry.
-/

namespace OMA.S_oeis_a241786

/-- The number of initial even exponents in the prime power factorization of `m`. -/
def nbev (m : ℕ) : ℕ :=
  ((Nat.primeFactorsList m).dedup.takeWhile fun p => m.factorization p % 2 == 0).length

/-- Conjecture 1): `A241786(n) > 0` for all `n`. -/
theorem main : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ nbev (2 * k).factorial = n := by
  sorry

end OMA.S_oeis_a241786
