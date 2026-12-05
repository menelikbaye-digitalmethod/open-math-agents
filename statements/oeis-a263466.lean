import Mathlib

/-!
# A263466: least `k` such that `prime(n)` is the smallest prime `p` with `k^2 + p^2` prime

Source: https://oeis.org/A263466
Credit: @trnorga

For each `n`, A263466 gives the least `k` such that the `n`-th prime is the smallest prime `p`
for which `k^2 + p^2` is also prime, and `0` if there is no such `k`. The entry records a
conjecture of A263977: if `k > 0` is even, then `k^2 + p^2` is prime for some prime `p`. That is,
no even `k > 0` gives the value `0` here, and A263977 reports the claim checked for all
`k <= 12 * 10^7`.

`main` states exactly that: every positive even `k` admits a prime `p` with `k^2 + p^2` prime.
The first 12 terms of A263466, recomputed from the definition above, agree with the b-file, and
the claim itself was checked for every even `k <= 4000` (each has a witness `p`, e.g. `k = 2`
takes `p = 3`, `k = 100` takes `p = 3`, `k = 1000` takes `p = 11`).
-/

namespace OMA.S_oeis_a263466

theorem main : ∀ k : ℕ, 0 < k → Even k → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (k ^ 2 + p ^ 2) := by
  sorry

end OMA.S_oeis_a263466
