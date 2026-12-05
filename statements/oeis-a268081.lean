import Mathlib

/-!
# OEIS A268081: a(n) = 2 infinitely often

Source: https://oeis.org/A268081

Credit: @max-otc

Claim: a(n) = 2 for infinitely many n, where a(n) is the least positive integer k such that 3^n-1 and k^n-1 are relatively prime (offset 1).
Conventions: n ≥ 1. The natural-number subtraction is safe because 3^n ≥ 1 and k^n ≥ 1 for k ≥ 1.
The claim is the conjecture referenced from A086892, as quoted in the comments of A268081.
-/

namespace OMA.S_oeis_a268081

/-- `a n` is the least positive integer `k` with `gcd (3^n - 1) (k^n - 1) = 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Nat.gcd (3 ^ n - 1) (k ^ n - 1) = 1}

theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = 2} := by
  sorry

end OMA.S_oeis_a268081
