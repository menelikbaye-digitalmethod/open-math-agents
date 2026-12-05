import Mathlib

/-!
# A129758: Smallest prime p such that there are primes q and r with the property that p, q and r form an arithmetic progression and their sum is the same as three times the n-th prime number.

Source: https://oeis.org/A129758
Credit: @jsnider3

Formalizes the conjecture of Alain Rocchelli (May 01 2024) recorded in A129758:
Limit_{N->oo} (Sum_{n=1..N} a(n)) / (Sum_{n=1..N} prime(n+2)) = 1.

Conventions:
* `prime n` is the n-th prime with prime 1 = 2, i.e. `Nat.nth Nat.Prime (n - 1)`.
* If p, q, r is an arithmetic progression of primes with p + q + r = 3 * prime(n), then
  q = prime(n), and the rule of the entry (take the triple with minimal common difference) makes
  a(n) the greatest prime p < prime(n) such that 2 * prime(n) - p is prime, as the entry states
  (Andrew Howroyd, Jul 30 2026). This is `a n`, with the value 0 if no such prime exists.
* The sequence has offset 3 (a(3) = 3, from 3 + 5 + 7 = 15), so the numerator sums a(n) over
  3 <= n <= N; the denominator is Sum_{n=1..N} prime(n+2) as written. Changing finitely many terms
  of either sum does not affect the limit, since both sums tend to infinity.
* `a n` reproduces the 24 listed terms 3, 3, 5, 7, 11, 7, 17, ... (checked with a separate program).
  The ratio is computed in the reals.
-/

namespace OMA.S_oeis_a129758

/-- The n-th prime, 1-indexed: prime 1 = 2. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The greatest prime p < prime(n) with 2 * prime(n) - p prime (0 if there is none). -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun p => p.Prime ∧ (2 * prime n - p).Prime) (prime n - 1)

/-- Rocchelli's conjecture recorded in A129758. -/
theorem main :
    Filter.Tendsto (fun N : ℕ =>
      ((∑ n ∈ Finset.Icc 3 N, a n : ℕ) : ℝ) / ((∑ n ∈ Finset.Icc 1 N, prime (n + 2) : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a129758
