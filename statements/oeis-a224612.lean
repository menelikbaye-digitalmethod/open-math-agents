import Mathlib

/-!
# OEIS A224612: existence of a(n)

Source: https://oeis.org/A224612
Credit: @max-otc

Let p = prime(n). The sequence is the smallest j such that q = 2*j*p^3-1, r = 2*j*p*q^2-1, s = 2*j*p*r^2-1 and 2*j*p*s^2-1 are all prime.
Claim (conjecture): for every n ≥ 1 such a j ≥ 1 exists, so a(n) is defined.
Conventions: offset 1, prime(n) = Nat.nth Nat.Prime (n-1), j ranges over positive naturals. All the subtracted terms are at least 1, so ℕ subtraction is not truncated.
-/

namespace OMA.S_oeis_a224612

/-- The chain of four numbers built from p and j is all prime. -/
def Good (p j : ℕ) : Prop :=
  Nat.Prime (j * 2 * p ^ 3 - 1) ∧
  Nat.Prime (j * p * 2 * (j * 2 * p ^ 3 - 1) ^ 2 - 1) ∧
  Nat.Prime (j * p * 2 * (j * p * 2 * (j * 2 * p ^ 3 - 1) ^ 2 - 1) ^ 2 - 1) ∧
  Nat.Prime (j * p * 2 * (j * p * 2 * (j * p * 2 * (j * 2 * p ^ 3 - 1) ^ 2 - 1) ^ 2 - 1) ^ 2 - 1)

/-- For every n ≥ 1, some j ≥ 1 makes the chain prime for p = prime(n). -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ j : ℕ, 1 ≤ j ∧ Good (Nat.nth Nat.Prime (n - 1)) j := by
  sorry

end OMA.S_oeis_a224612
