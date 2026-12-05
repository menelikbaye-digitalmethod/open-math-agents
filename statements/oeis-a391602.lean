import Mathlib

/-!
# OEIS A391602: largest m with pi(gpf(m(m+1))) - omega(m(m+1)) = n

Source: https://oeis.org/A391602
Credit: Sudharsan Rajendiran

A391602(n) (offset 0) is the largest number `m` such that A391449(m) = n, where
A391449(m) = `delta(m) = π(gpf(m(m+1))) - ω(m(m+1))` (`π` the prime counting function, `gpf` the greatest
prime factor, `ω` the number of distinct prime factors). The listed values are `a(0) = 633555`,
`a(1) = 80061344`, ... found by a search up to `m = 2*10^14`, and the authors conjecture that this is
sufficient to justify the finality of `a(0)` and `a(1)` (and likely `a(2)`).

We state the finality of `a(1)`: `80061344` is the largest `m ≥ 1` with `delta(m) = 1`. The finality of
`a(0) = 633555` is the statement that A141399 (the `k` with `k(k+1)` divisible by an initial segment of
the primes only) has no terms beyond 633555, which belongs to that entry; the softer claim about `a(2)`
(only likely) is not stated.

Conventions: `gpf(m(m+1))` is the maximum of `(m * (m + 1)).primeFactors` (taken as `Finset.sup`), `ω` is
the cardinality of that set, and `π = Nat.primeCounting`; since `π(gpf) ≥ ω`, the natural-number
subtraction is exact.
-/

namespace OMA.S_oeis_a391602

/-- A391449(m): `π(gpf(m(m+1))) - ω(m(m+1))`. -/
def delta (m : ℕ) : ℕ :=
  Nat.primeCounting ((m * (m + 1)).primeFactors.sup id) - (m * (m + 1)).primeFactors.card

theorem main : IsGreatest {m : ℕ | 1 ≤ m ∧ delta m = 1} 80061344 := by
  sorry

end OMA.S_oeis_a391602
