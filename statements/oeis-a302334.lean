import Mathlib

/-!
# OEIS A302334: floor of the binomial-weighted average of primes

Source: https://oeis.org/A302334
Credit: @max-otc

Claim: the second differences of a(n) = floor(sum_{k=0..2n-2} C(2n-2,k) * prime(k+1) / 2^(2n-2)) lie in [-2,2].
Conventions: offset 1, and the conjecture is stated for all n ≥ 1, i.e. a(n+2) - 2a(n+1) + a(n) ∈ [-2,2].
prime(k+1) is Nat.nth Nat.Prime k (0-indexed). The division is ℕ floor division, which is the floor.
-/

namespace OMA.S_oeis_a302334

/-- A302334 (offset 1): floor of the binomial-weighted average of the first 2n-1 primes. -/
noncomputable def a (n : ℕ) : ℕ :=
  (∑ k ∈ Finset.range (2 * n - 2 + 1), (2 * n - 2).choose k * Nat.nth Nat.Prime k) / 2 ^ (2 * n - 2)

theorem main : ∀ n : ℕ, 1 ≤ n →
    -2 ≤ (a (n + 2) : ℤ) - 2 * (a (n + 1) : ℤ) + (a n : ℤ) ∧
    (a (n + 2) : ℤ) - 2 * (a (n + 1) : ℤ) + (a n : ℤ) ≤ 2 := by
  sorry

end OMA.S_oeis_a302334
