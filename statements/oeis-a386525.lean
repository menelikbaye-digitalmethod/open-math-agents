import Mathlib

/-!
# A386525: decreasing runs of the minimal semiperimeter

Source: https://oeis.org/A386525
Credit: @jarrettbranch

A386525: `a(n)` is the least `k` such that at least `n` terms of A063655 starting from index `k` are
strictly decreasing. A063655(m) is the smallest semiperimeter of an integral rectangle of area
`m`, i.e. the minimum of `d + m/d` over the divisors `d` of `m`. The entry records:
*Lai and Reinfeld conjecture that the sequence is infinite.*

Conventions:
* `semi m` is the minimum of `d + m / d` over `d ∈ Nat.divisors m`, for `m ≥ 1`.
* "`n` terms starting from index `k` are strictly decreasing" means
  `semi k > semi (k+1) > ... > semi (k+n-1)`. The sequence is infinite exactly when such a `k`
  exists for every `n`. `main` states this.
-/

namespace OMA.S_oeis_a386525

/-- A063655: the smallest semiperimeter `d + m/d` of an integral rectangle of area `m`. -/
noncomputable def semi (m : ℕ) : ℕ := sInf {s | ∃ d ∈ Nat.divisors m, s = d + m / d}

/-- The conjecture of Lai and Reinfeld (OEIS A386525): for every `n` there are `n` consecutive
strictly decreasing terms of A063655. -/
theorem main : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∀ i : ℕ, i + 1 < n → semi (k + i + 1) < semi (k + i) := by
  sorry

end OMA.S_oeis_a386525
