import Mathlib

/-!
# OEIS A382590

Source: https://oeis.org/A382590
Credit: @saques

A382590: `a(n) = a(n-1)*b(n-2) + a(n-2)*b(n-1)` and `b(n) = a(n-1)*b(n-2) - a(n-2)*b(n-1)`,
starting with `a(0) = b(0) = b(1) = 1` and `a(1) = 2`.
Data: 1, 2, 3, 5, 8, 18, 20, 896, 27072, 32814080, -149545811968, …

Conjecture (Bryle Morga, 2025): for any `k > 1`, if you take the `k`-th prime factor of each term,
you get an eventually periodic sequence.

## Formalization notes

* `ab n = (a n, b n)`; terms are integers (they can be negative), so prime factors are those of
  `|a(n)|` (`Int.natAbs`).
* "The `k`-th prime factor" is read as the `k`-th smallest *distinct* prime factor. This is the
  reading of the linked MathOverflow question (question 490330, by the proposer), whose examples
  list distinct primes (e.g. the cycle `(3, 5, 7)` for `k = 2`); counted with multiplicity the
  `k`-th smallest factor would eventually be `2` (since `a(n)` is divisible by a growing power
  of `2`), which does not match those examples.
* When `|a(n)|` has fewer than `k` distinct prime factors, the value is taken to be `0` (the source
  does not fix a convention; any fixed non-prime placeholder gives an equivalent statement).
* Eventually periodic: there are `N` and a period `p > 0` with `f(n + p) = f(n)` for all `n ≥ N`.
-/

namespace OMA.S_oeis_a382590

/-- The pair `(a n, b n)`. -/
def ab : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | 1 => (2, 1)
  | (n + 2) =>
    ((ab (n + 1)).1 * (ab n).2 + (ab n).1 * (ab (n + 1)).2,
     (ab (n + 1)).1 * (ab n).2 - (ab n).1 * (ab (n + 1)).2)

/-- A382590. -/
def a (n : ℕ) : ℤ := (ab n).1

/-- The `k`-th smallest distinct prime factor of `m` (`k ≥ 1`), or `0` if there is none. -/
def kthPrimeFactor (k m : ℕ) : ℕ :=
  ((Nat.primeFactors m).sort (· ≤ ·)).getD (k - 1) 0

/-- Conjecture: for every `k > 1`, the sequence of `k`-th prime factors of `|a(n)|` is
eventually periodic. -/
theorem main : ∀ k : ℕ, 1 < k → ∃ N p : ℕ, 0 < p ∧
    ∀ n, N ≤ n → kthPrimeFactor k (a (n + p)).natAbs = kthPrimeFactor k (a n).natAbs := by
  sorry

end OMA.S_oeis_a382590
