import Mathlib

/-!
# OEIS A227285: first primes of 11-term prime arithmetic progressions with difference 2310

Source: https://oeis.org/A227285
Credit: Sudharsan Rajendiran

A227285 lists the first terms of arithmetic progressions of 11 primes with common difference 2310.
The entry records the conjecture that the minimal possible common difference of an arithmetic
progression of `k` primes (an AP-k) is `k#` (the primorial of `k`) for all `k > 7`. The general
statement is formalized under A227283; here we state the case of this sequence, `k = 11`:
`11# = 2310` is the least positive `d` for which some `p` has `p, p + d, ..., p + 10 d` all prime.

Conventions: an AP-11 of primes with difference `d` is given by its first term `p` with
`(p + i * d).Prime` for all `i < 11`; the common difference is required to be positive.
-/

namespace OMA.S_oeis_a227285

/-- `d` is the common difference of some arithmetic progression of `k` primes. -/
def IsAPDiff (k d : ℕ) : Prop := 0 < d ∧ ∃ p : ℕ, ∀ i < k, (p + i * d).Prime

theorem main : IsLeast {d : ℕ | IsAPDiff 11 d} 2310 := by
  sorry

end OMA.S_oeis_a227285
