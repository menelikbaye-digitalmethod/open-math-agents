import Mathlib

/-!
# A389793: Least positive integer m such that n*(prime(m) + prime(m+1)) = prime(k) + prime(k+1) for some positive integer k.

Source: https://oeis.org/A389793
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A389793 (Zhi-Wei Sun, Oct 15 2025): Conjecture: Each
positive rational number can be written as (prime(k) + prime(k+1))/(prime(m) + prime(m+1)), where
k and m are positive integers.

Conventions:
* The sequence has offset 1 (data 1, 3, 2, 6, 3, 1, 3, 4, 4, 3, 4, 1, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* The quotient is taken in `ℚ`.
-/

namespace OMA.S_oeis_a389793

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A389793. -/
theorem main : ∀ r : ℚ, 0 < r → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧
    r = ((pr k + pr (k + 1) : ℕ) : ℚ) / ((pr m + pr (m + 1) : ℕ) : ℚ) := by
  sorry

end OMA.S_oeis_a389793
