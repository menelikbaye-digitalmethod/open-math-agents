import Mathlib

/-!
# A306401: smallest k dividing 2^k + 1 with n distinct prime factors

Source: https://oeis.org/A306401
Credit: @jarrettbranch

A306401 is the smallest integer `k` with `k | 2^k + 1` such that `omega(k) = n`:
`1, 3, 171, 97641, 143239347, ...` (offset 0). The entry records: *Conjecture: a(n) | a(n+1).*

Conventions:
* `omega(k)` is the number of distinct prime factors, `k.primeFactors.card`. `k` ranges over
  positive integers.
* `a n` is the least such `k` (`sInf`, which would be `0` if none existed; the entry's data show
  that the first terms exist).
-/

namespace OMA.S_oeis_a306401

/-- `a n`: the smallest `k ≥ 1` with `k ∣ 2^k + 1` and exactly `n` distinct prime factors. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | 1 ≤ k ∧ k ∣ 2 ^ k + 1 ∧ k.primeFactors.card = n}

/-- OEIS A306401 conjecture: `a(n) ∣ a(n+1)` for every `n`. -/
theorem main : ∀ n : ℕ, a n ∣ a (n + 1) := by
  sorry

end OMA.S_oeis_a306401
