import Mathlib

/-!
# A297573: Least positive integer m such that m*n divides F(m+n), where F(k) denotes the k-th Fibonacci number A000045(k).

Source: https://oeis.org/A297573
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A297573 (Zhi-Wei Sun, Jan 01 2018): Conjecture: a(n)
exists for any n > 0.

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 2, 14170, 6, 1, 136, 207, 28340, 979, 12, ...).
* F(k) is the Fibonacci number `Nat.fib k`; a(n) exists when a positive integer m with m*n
  dividing F(m+n) exists.
-/

namespace OMA.S_oeis_a297573

/-- The conjecture recorded in A297573. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ m * n ∣ Nat.fib (m + n) := by
  sorry

end OMA.S_oeis_a297573
