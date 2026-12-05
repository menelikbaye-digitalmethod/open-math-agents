import Mathlib

/-!
# OEIS A324643: numbers k with bitand(2k, sigma(k))/2 = k = bitand(k, sigma(k) - k)

Source: https://oeis.org/A324643
Credit: Sudharsan Rajendiran

A324643 lists the numbers `k` such that `bitand(2k, sigma(k))/2 = k = bitand(k, sigma(k) - k)`, where
`bitand` is bitwise AND (A004198) and `sigma` is the sum of divisors. The OEIS entry states the
conjecture that there are no odd terms in this sequence (equivalent to the conjecture that there are
no odd perfect numbers). We state: every term is even.

Conventions: terms are positive integers (offset 1); `sigma k = ∑ d ∈ k.divisors, d`; bitwise AND
on `ℕ` is `Nat.land` (notation `&&&`), and `/` is natural-number (floor) division. For `k ≥ 1` we have
`sigma k ≥ k`, so `sigma k - k` is the ordinary difference.
-/

namespace OMA.S_oeis_a324643

/-- The sum of divisors `sigma(k)`. -/
def sigma (k : ℕ) : ℕ := ∑ d ∈ k.divisors, d

/-- The defining property of A324643. -/
def P (k : ℕ) : Prop :=
  0 < k ∧ (2 * k &&& sigma k) / 2 = k ∧ (k &&& (sigma k - k)) = k

/-- There are no odd terms in A324643. -/
theorem main : ∀ k : ℕ, P k → Even k := by
  sorry

end OMA.S_oeis_a324643
