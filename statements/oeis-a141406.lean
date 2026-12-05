import Mathlib

/-!
# OEIS A141406 / A141037: largest number in exactly one of the two sequences

Source: https://oeis.org/A141406
Credit: @max-otc

Claim (conjecture of J. Lowell): 3600 is the largest positive integer that belongs to exactly one of A141406 and A141037.
Conventions: both sequences have offset 1 and range over n ≥ 1. A141406 uses divisors d with d < sqrt(n), written d*d < n. A141037 uses divisors d with d <= sqrt(n), written d*d <= n. A number n is a term when its sum is strictly greater than the sum for every m with 1 ≤ m < n (vacuous for n = 1).
-/

namespace OMA.S_oeis_a141406

/-- Sum of divisors d of n with d < sqrt n. -/
def S1 (n : ℕ) : ℕ := ∑ d ∈ (Nat.divisors n).filter (fun d => d * d < n), d

/-- Sum of divisors d of n with d <= sqrt n. -/
def S2 (n : ℕ) : ℕ := ∑ d ∈ (Nat.divisors n).filter (fun d => d * d ≤ n), d

/-- Membership in A141406 (for n ≥ 1). -/
def P (n : ℕ) : Prop := ∀ m : ℕ, 1 ≤ m → m < n → S1 m < S1 n

/-- Membership in A141037 (for n ≥ 1). -/
def Q (n : ℕ) : Prop := ∀ m : ℕ, 1 ≤ m → m < n → S2 m < S2 n

theorem main : IsGreatest {n : ℕ | 1 ≤ n ∧ Xor' (P n) (Q n)} 3600 := by
  sorry

end OMA.S_oeis_a141406
