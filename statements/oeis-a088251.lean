import Mathlib

/-!
# A088251: A088250(n) + 1

Source: https://oeis.org/A088251
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

A088251(n) = A088250(n) + 1, where A088250(n) is the smallest positive integer k
such that r*k + 1 is prime for all r = 1, ..., n.
Conjectures:
(1) The sequence is infinite (such a prime p = k + 1 exists for every n >= 1).
(2) For every n >= 1, there are infinitely many arithmetic progressions of n
    consecutive primes.
-/

namespace OMA.S_oeis_a088251

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, 2 ≤ p ∧ ∀ r : ℕ, 1 ≤ r → r ≤ n → (r * (p - 1) + 1).Prime) ∧
    (∀ n : ℕ, 1 ≤ n →
      Set.Infinite {i : ℕ | ∃ d : ℕ, 0 < d ∧
        ∀ j : ℕ, j < n → Nat.nth Nat.Prime (i + j) = Nat.nth Nat.Prime i + j * d}) := by
  sorry

end OMA.S_oeis_a088251
