import Mathlib

/-!
# A101083: a weak form of Grimm's conjecture

Source: https://oeis.org/A101083

The OEIS entry records the unproved statement that if the interval
`[n + 1, n + k]` contains no prime, then
`(n + 1) * ... * (n + k)` has at least `k` distinct prime divisors.

The product is written as `Nat.descFactorial (n + k) k`.
-/

namespace OMA.S_oeis_a101083

/-- If `k > 0` and `[n + 1, n + k]` has no prime, then the product of its
members has at least `k` distinct prime divisors. -/
theorem main : ∀ n k : ℕ, 0 < k →
    (∀ m : ℕ, n < m → m ≤ n + k → ¬ m.Prime) →
    k ≤ (Nat.descFactorial (n + k) k).primeFactors.card := by
  sorry

end OMA.S_oeis_a101083
