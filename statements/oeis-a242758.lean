import Mathlib

/-!
# A242758: Shevelev's conjecture max(A242719(n), A242720(n)) <= prime(n)^4

Source: https://oeis.org/A242758
Credit: @Jakeybakeypants

Write lpf(m) for the least prime factor of m (A020639). For n >= 2 the entry and
its two companions are defined by

* A242758(n): smallest even k such that lpf(k-1) > lpf(k-3) >= prime(n);
* A242719(n): smallest even k such that lpf(k-3) > lpf(k-1) >= prime(n);
* A242720(n): smallest even k such that the pair {k-3, k-1} is not a twin prime
  pair and lpf(k-1) > lpf(k-3) >= prime(n).

All three have offset 2, e.g. A242719(2) = 10 and A242720(2) = 12.

Comments section of A242758 (V. Shevelev, Jun 01 2014):
  It is easy to prove that min(A242719(n), A242720(n)) >= prime(n)^2+1, while we
  conjecture that max(A242719(n), A242720(n)) <= prime(n)^4. Thus this conjecture
  implies there are infinitely many twin primes.

Formalization. A least element of a set of natural numbers is at most `B` exactly
when the set has some element that is at most `B`. So the conjecture says that for
every n >= 2, with p = prime(n), there is an even k <= p^4 satisfying the
condition defining A242719(n), and an even k <= p^4 satisfying the condition
defining A242720(n). (In particular both sequences are asserted to be defined.)

* `Nat.nth Nat.Prime (n - 1)` is prime(n), the n-th prime with prime(1) = 2.
* lpf is `Nat.minFac`. Only k > 3 is considered, so that k - 3 and k - 1 are the
  usual positive integers; since `Nat.minFac 1 = 1 < 3 <= prime(n)`, the value
  k = 4 never qualifies, in agreement with lpf(1) = 1.
-/

namespace OMA.S_oeis_a242758

/-- Shevelev's conjecture: for `n ≥ 2`, both A242719(n) and A242720(n) are at most
`prime(n)^4`. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    (∃ k : ℕ, Even k ∧ 3 < k ∧ k ≤ (Nat.nth Nat.Prime (n - 1)) ^ 4 ∧
      Nat.nth Nat.Prime (n - 1) ≤ Nat.minFac (k - 1) ∧
      Nat.minFac (k - 1) < Nat.minFac (k - 3)) ∧
    (∃ k : ℕ, Even k ∧ 3 < k ∧ k ≤ (Nat.nth Nat.Prime (n - 1)) ^ 4 ∧
      ¬ (Nat.Prime (k - 3) ∧ Nat.Prime (k - 1)) ∧
      Nat.nth Nat.Prime (n - 1) ≤ Nat.minFac (k - 3) ∧
      Nat.minFac (k - 3) < Nat.minFac (k - 1)) := by
  sorry

end OMA.S_oeis_a242758
