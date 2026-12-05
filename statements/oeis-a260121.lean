import Mathlib

/-!
# A260121: Least positive integer k such that prime(k*n)^2 - 2 = prime(j*n) for some j > 0.

Source: https://oeis.org/A260121
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A260121 (Zhi-Wei Sun, Jul 17 2015): The conjecture in
A260120 implies that a(n) exists for any n > 0, which is stronger than the conjecture in A253257.

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 2, 4, 8, 45, 1, 15, 34, 9, 146, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* a(n) exists when there are positive integers k and j with prime(k*n)^2 - 2 = prime(j*n), written
  without subtraction.
-/

namespace OMA.S_oeis_a260121

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A260121. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ k j : ℕ, 0 < k ∧ 0 < j ∧ pr (k * n) ^ 2 = pr (j * n) + 2 := by
  sorry

end OMA.S_oeis_a260121
