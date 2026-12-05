import Mathlib

/-!
# A334353: Least positive integer m relatively prime to n such that sigma(m*n) is a fourth power, where sigma(k) is the sum of the divisors of k.

Source: https://oeis.org/A334353
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A334353 (Zhi-Wei Sun, Apr 24 2020): Conjecture: For any
positive integers k and m, there is a positive integer n relatively prime to m such that
sigma(m*n) is a k-th power.

Conventions:
* The sequence has offset 1 (data 1, 255, 170, 3783, 102, 85, 31, 39063, 34711, 51, 85, 1261,
  ...).
* sigma(j) is the sum of the divisors of j; a k-th power is t^k for a natural number t. The terms
  of the sequence are the least such n (called m in the name) for k = 4.
-/

namespace OMA.S_oeis_a334353

/-- The conjecture recorded in A334353. -/
theorem main : ∀ k m : ℕ, 0 < k → 0 < m → ∃ n : ℕ, 0 < n ∧ Nat.Coprime n m ∧
    ∃ t : ℕ, ∑ d ∈ (m * n).divisors, d = t ^ k := by
  sorry

end OMA.S_oeis_a334353
