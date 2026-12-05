import Mathlib

/-!
# OEIS A074964: k with max sigma(x y) over 1 <= x, y <= k equal to sigma(k^2)

Source: https://oeis.org/A074964
Credit: Sudharsan Rajendiran

A074964 lists the numbers `k` such that `max { sigma(x y) : 1 ≤ x ≤ k, 1 ≤ y ≤ k } = sigma(k^2)`.
Reinhard Zumkeller (Nov 14 2011) conjectured that it is a subsequence of A066522, the numbers `m`
whose divisors `≤ sqrt(m)` are consecutive, from `1` up to some number (which would imply that
A074964 is finite). We state the subsequence claim.

Conventions: since `x = y = k` is allowed, the maximum equals `sigma(k^2)` exactly when
`sigma(x y) ≤ sigma(k^2)` for all `x, y ∈ [1, k]`. The A066522 property of `m` is stated as: for
every divisor `d` of `m` with `d^2 ≤ m`, every `e` with `1 ≤ e ≤ d` divides `m` (so the divisors up
to `sqrt(m)` form an initial segment `1, 2, ..., k`). `sigma` is `ArithmeticFunction.sigma 1`.
-/

namespace OMA.S_oeis_a074964

/-- `k` is in A074964. -/
def InA074964 (k : ℕ) : Prop :=
  0 < k ∧ ∀ x ∈ Finset.Icc 1 k, ∀ y ∈ Finset.Icc 1 k,
    ArithmeticFunction.sigma 1 (x * y) ≤ ArithmeticFunction.sigma 1 (k ^ 2)

/-- `m` is in A066522: its divisors `≤ sqrt(m)` are `1, 2, ..., k` for some `k`. -/
def InA066522 (m : ℕ) : Prop :=
  0 < m ∧ ∀ d ∈ Nat.divisors m, d * d ≤ m → ∀ e : ℕ, 1 ≤ e → e ≤ d → e ∣ m

theorem main : ∀ k : ℕ, InA074964 k → InA066522 k := by
  sorry

end OMA.S_oeis_a074964
