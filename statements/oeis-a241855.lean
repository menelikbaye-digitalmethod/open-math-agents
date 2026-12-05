import Mathlib

/-!
# A241855: Array t(n,k) of sum of successive even powers of primes, where
t(n,k) = sum_(j=0..k-1) prime(n)^(2j), with n>=1 and k>=0, read by ascending antidiagonals.

Source: https://oeis.org/A241855
Credit: @Squee451

The array begins (rows n = 1, 2, 3 for the primes 2, 3, 5; columns k = 0, 1, 2, 3, ...):
0, 1, 5, 21, 85, ...; 0, 1, 10, 91, 820, ...; 0, 1, 26, 651, 16276, ...

Conjecture (in the entry's comments; the entry is by Jean-François Alcover, Apr 30 2014): any
term, except 0 and 1, is never a square.

Conventions.
* The terms of the array are the sums `∑_{j<k} p^(2j)` for `p` prime and `k ≥ 0`. The terms 0 and
  1 are exactly those with `k = 0` and `k = 1`, and every term with `k ≥ 2` exceeds 1, so the
  conjecture is: for every prime `p` and every `k ≥ 2` the sum is not a perfect square.
  The statement quantifies over the prime `p` directly instead of over its index `n`.
-/

namespace OMA.S_oeis_a241855

theorem main : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 2 ≤ k →
    ¬ IsSquare (∑ j ∈ Finset.range k, p ^ (2 * j)) := by
  sorry

end OMA.S_oeis_a241855
