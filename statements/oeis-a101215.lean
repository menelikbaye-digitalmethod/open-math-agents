import Mathlib

/-!
# A101215: Numbers n such that concatenation of n with 54321 is a prime.

Source: https://oeis.org/A101215
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture 1: For any integer `N` ending in 1, 3, 7, or 9, there are infinitely many positive
integers `n` such that the base-10 concatenation `nN` is prime.
Conjecture 2: For any positive integer `N`, there are infinitely many positive integers `n`
such that the base-10 concatenation `Nn` is prime.
-/

namespace OMA.S_oeis_a101215

/-- Base-10 concatenation of two natural numbers `a` and `b`. -/
def concat10 (a b : ℕ) : ℕ :=
  a * 10 ^ (if b = 0 then 1 else (Nat.digits 10 b).length) + b

theorem main :
    (∀ N : ℕ, (N % 10 = 1 ∨ N % 10 = 3 ∨ N % 10 = 7 ∨ N % 10 = 9) →
      {n : ℕ | 1 ≤ n ∧ Nat.Prime (concat10 n N)}.Infinite) ∧
    (∀ N : ℕ, 1 ≤ N →
      {n : ℕ | 1 ≤ n ∧ Nat.Prime (concat10 N n)}.Infinite) := by
  sorry

end OMA.S_oeis_a101215
