import Mathlib

/-!
# A369615: prime powers whose neighbors have prime greatest odd divisors

Source: https://oeis.org/A369615
Credit: @jarrettbranch

A369615 lists the powers of primes (A000961) whose neighbors have a prime number as their greatest
odd divisor: `4, 11, 13, 23, 25, 27, 47, 81, 193, 383, 2187, 1594323`. The entry records:
*From Jon E. Schoenfield, Jan 28 2024: If it exists, a(13) > 10^2000. Conjecture: a(12) = 1594323
is the final term of the sequence.*

Conventions:
* The greatest odd divisor of `m ≥ 1` is `m / 2^v` with `v = m.factorization 2`.
* A000961 also contains `1`, whose neighbor `0` has no greatest odd divisor; `1` is not a term. So
  the terms are the prime powers `q` (`IsPrimePow q`, i.e. `p^k` with `k ≥ 1`) such that the
  greatest odd divisors of `q - 1` and `q + 1` are prime.
* `1594323 = 3^13` is a term, so "it is the final term" says that every term is at most
  `1594323`. `main` states this.
-/

namespace OMA.S_oeis_a369615

/-- The greatest odd divisor of `m`. -/
def oddPart (m : ℕ) : ℕ := m / 2 ^ m.factorization 2

/-- The terms of A369615. -/
def terms : Set ℕ := {q | IsPrimePow q ∧ (oddPart (q - 1)).Prime ∧ (oddPart (q + 1)).Prime}

/-- Schoenfield's conjecture (OEIS A369615): `1594323` is the last term. -/
theorem main : ∀ q ∈ terms, q ≤ 1594323 := by
  sorry

end OMA.S_oeis_a369615
