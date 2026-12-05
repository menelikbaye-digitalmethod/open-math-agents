import Mathlib

/-!
# A083339: a(n) is the number of distinct prime factors of n that occur in partitions into two primes when n is even and into three primes when n is odd.

Source: https://oeis.org/A083339
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

If n is even, a(n) = A010051(n/2), if n is an odd prime, a(n) = 0, and for odd composites (conjecturally), a(n) = A001221(n).
-/

namespace OMA.S_oeis_a083339

theorem main :
    ∀ n : ℕ, Odd n → 1 < n → ¬ Nat.Prime n →
      ∀ p : ℕ, Nat.Prime p → p ∣ n →
        ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  sorry

end OMA.S_oeis_a083339
