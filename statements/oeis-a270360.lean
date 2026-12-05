import Mathlib

/-!
# A270360: least positive k with gcd(5^n-1, k^n-1) = 1

Source: https://oeis.org/A270360
Credit: @max-otc

Claim: a(n) = 2 for infinitely many n, where a(n) is the least positive integer k such that 5^n-1 and k^n-1 are relatively prime.
Conventions: offset 1, so n ≥ 1. For k ≥ 1 the natural-number subtraction k^n - 1 is exact. k = 1 gives k^n - 1 = 0 and gcd = 5^n-1 ≠ 1, so it never qualifies.
Not stated here: the OEIS comment's reference to the conjecture in A270390 (the heuristic motivation) and the question whether all terms are even.
-/

namespace OMA.S_oeis_a270360

/-- `a n` is the least positive integer `k` with `gcd (5^n - 1) (k^n - 1) = 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Nat.gcd (5 ^ n - 1) (k ^ n - 1) = 1}

theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = 2} := by
  sorry

end OMA.S_oeis_a270360
