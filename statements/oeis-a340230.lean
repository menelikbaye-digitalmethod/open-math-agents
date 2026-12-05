import Mathlib

/-!
# OEIS A340230: runs of consecutive numbers with doubling numbers of divisors

Source: https://oeis.org/A340230
Credit: Sudharsan Rajendiran

A340230(n) is the smallest number `m` such that `m, m + 1, ..., m + n - 1` have
`k, 2k, 4k, ..., 2^(n-1) k` divisors respectively, i.e.
`tau(m) = tau(m+1)/2 = tau(m+2)/4 = ... = tau(m+n-1)/2^(n-1)`.
Jaroslav Krizek conjectured that `a(7) = 213536830501` (this value was later added to the data by
Martin Ehrenstein, Feb 06 2021). We state `a(7) = 213536830501`.

Conventions: `m` ranges over positive integers; `tau` is `Nat.divisors` cardinality; the condition is
`tau(m + i) = 2^i * tau(m)` for all `i < n`; the smallest such `m` is expressed with `IsLeast`.
-/

namespace OMA.S_oeis_a340230

/-- `m, m+1, ..., m+n-1` have `k, 2k, ..., 2^(n-1) k` divisors, with `k = tau(m)`. -/
def Good (n m : ℕ) : Prop :=
  ∀ i < n, (m + i).divisors.card = 2 ^ i * m.divisors.card

theorem main : IsLeast {m : ℕ | 1 ≤ m ∧ Good 7 m} 213536830501 := by
  sorry

end OMA.S_oeis_a340230
