import Mathlib

/-!
# A090315: Least k such that k and digit reversal of k both have n divisors

Source: https://oeis.org/A090315
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Least k such that k and digit reversal of k both have n divisors, or 0 if no
such number exists.
Conjecture: There are infinitely many nonzero terms as well as infinitely many
zeros in this sequence.
-/

namespace OMA.S_oeis_a090315

/-- Base-10 digit reversal of a natural number. -/
def revNum (k : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 k).reverse

/-- Whether there exists k > 0 such that both k and revNum k have n divisors. -/
def hasReversibleDivisorCount (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (Nat.divisors k).card = n ∧ (Nat.divisors (revNum k)).card = n

theorem main :
    Set.Infinite {n : ℕ | 0 < n ∧ hasReversibleDivisorCount n} ∧
    Set.Infinite {n : ℕ | 0 < n ∧ ¬ hasReversibleDivisorCount n} := by
  sorry

end OMA.S_oeis_a090315
