import Mathlib

/-!
# OEIS A227283: first primes of 8-term prime arithmetic progressions with difference 210

Source: https://oeis.org/A227283
Credit: Sudharsan Rajendiran

A227283 lists the first terms of arithmetic progressions of 8 primes with common difference 210.
The entry records the conjecture that the minimal possible common difference of an arithmetic
progression of `k` primes (an AP-k) is `k#` (the primorial of `k`, the product of all primes
`≤ k`) for all `k > 7`. We state: for every `k > 7`, `k#` is the least positive `d` for which some
prime `p` has `p, p + d, ..., p + (k - 1) d` all prime.

Conventions: an AP-k of primes with difference `d` is given by its first term `p` with
`(p + i * d).Prime` for all `i < k`; the common difference is required to be positive;
`primorial k` is Mathlib's product of the primes `≤ k`.
-/

namespace OMA.S_oeis_a227283

/-- `d` is the common difference of some arithmetic progression of `k` primes. -/
def IsAPDiff (k d : ℕ) : Prop := 0 < d ∧ ∃ p : ℕ, ∀ i < k, (p + i * d).Prime

theorem main : ∀ k : ℕ, 7 < k → IsLeast {d : ℕ | IsAPDiff k d} (primorial k) := by
  sorry

end OMA.S_oeis_a227283
