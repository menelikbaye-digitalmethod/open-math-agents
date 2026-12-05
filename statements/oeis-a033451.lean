import Mathlib

/-!
# A033451: Initial prime in set of 4 consecutive primes with common difference 6.

Source: https://oeis.org/A033451
Credit: @Cameron-Lyons

The comments of A033451 carry one conjecture:

*It is conjectured that there exist arbitrarily long sequences of consecutive primes in arithmetic
progression. As of March 2013 the record is 10 primes.*

The next comment stresses that the progressions are of CONSECUTIVE primes (unlike Green–Tao).

Reading: for every length `k` there are `k` consecutive primes `prime(n), prime(n+1), …,
prime(n+k-1)` forming an arithmetic progression, i.e. `prime(n+i) = prime(n) + i*d` for all
`i < k` and some common difference `d`. Primes are indexed from 0 with `Nat.nth Nat.Prime`
(`Nat.nth Nat.Prime 0 = 2`). No positivity condition on `d` is needed: consecutive primes are
strictly increasing, so for `k ≥ 2` the difference is automatically positive.

Written with Antigravity (AI-assisted).
-/

namespace OMA.S_oeis_a033451

theorem main :
    ∀ k : ℕ, ∃ n d : ℕ, ∀ i < k, Nat.nth Nat.Prime (n + i) = Nat.nth Nat.Prime n + i * d := by
  sorry

end OMA.S_oeis_a033451
