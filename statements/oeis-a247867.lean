import Mathlib

/-!
# OEIS A247867: smallest prime in [k*sqrt(k), k*sqrt(k+2)] for lesser twin primes k

Source: https://oeis.org/A247867
Credit: Sudharsan Rajendiran

A247867(n) is the smallest prime in the interval `[k*sqrt(k), k*sqrt(k+2)]`, where `k = A001359(n)`
is the n-th lesser twin prime, or 0 if there is no prime in this interval (offset 1; data 0, 13,
37, 71, 157, 263, ...). The entry conjectures that all terms `a(n)` with `n > 1` are positive, i.e.
that the interval contains a prime.

Conventions: `A001359` lists the lesser members `k` of twin prime pairs `(k, k+2)` in increasing
order, starting 3, 5, 11, so `n > 1` corresponds exactly to the lesser twin primes `k ≥ 5`. For
natural `p`, `k*sqrt(k) ≤ p ≤ k*sqrt(k+2)` is equivalent to `k^3 ≤ p^2 ≤ k^2*(k+2)`, which is how the
interval is written.
-/

namespace OMA.S_oeis_a247867

theorem main : ∀ k : ℕ, k.Prime → (k + 2).Prime → 5 ≤ k →
    ∃ p : ℕ, p.Prime ∧ k ^ 3 ≤ p ^ 2 ∧ p ^ 2 ≤ k ^ 2 * (k + 2) := by
  sorry

end OMA.S_oeis_a247867
