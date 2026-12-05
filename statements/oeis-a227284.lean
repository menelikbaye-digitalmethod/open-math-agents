import Mathlib

/-!
# OEIS A227284: first primes of 9-term prime arithmetic progressions with difference 210

Source: https://oeis.org/A227284
Credit: Sudharsan Rajendiran

A227284 lists the first terms of arithmetic progressions of 9 primes with common difference 210.
The entry records the conjecture that the minimal possible common difference of an arithmetic
progression of `k` primes (an AP-k) is `k#` (the primorial of `k`) for all `k > 7`. The general
statement is formalized under A227283; here we state the case of this sequence, `k = 9`:
`9# = 210` is the least positive `d` for which some `p` has `p, p + d, ..., p + 8 d` all prime.

Conventions: an AP-9 of primes with difference `d` is given by its first term `p` with
`(p + i * d).Prime` for all `i < 9`; the common difference is required to be positive.
-/

namespace OMA.S_oeis_a227284

/-- `d` is the common difference of some arithmetic progression of `k` primes. -/
def IsAPDiff (k d : ℕ) : Prop := 0 < d ∧ ∃ p : ℕ, ∀ i < k, (p + i * d).Prime

theorem main : IsLeast {d : ℕ | IsAPDiff 9 d} 210 := by
  sorry

end OMA.S_oeis_a227284
