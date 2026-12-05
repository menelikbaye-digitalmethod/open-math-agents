import Mathlib

/-!
# A099154: Largest number k such that the interval [k^2,(k+1)^2] contains not more than n pairs of twin primes.

Source: https://oeis.org/A099154
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

The interval [122^2, 123^2] is conjectured to be the last interval between two consecutive
squares containing no twin primes, and [213^2, 214^2] is conjectured to be the last interval
containing at most one pair of twin primes.
-/

namespace OMA.S_oeis_a099154

/-- Number of twin prime pairs `(p, p + 2)` contained in `[k^2, (k + 1)^2]`. -/
def twinPrimesInSquareInterval (k : ℕ) : ℕ :=
  ((Finset.Icc (k ^ 2) ((k + 1) ^ 2)).filter
    (fun p => p + 2 ≤ (k + 1) ^ 2 ∧ Nat.Prime p ∧ Nat.Prime (p + 2))).card

theorem main :
    (∀ k : ℕ, 122 < k → 1 ≤ twinPrimesInSquareInterval k) ∧
    (∀ k : ℕ, 213 < k → 2 ≤ twinPrimesInSquareInterval k) := by
  sorry

end OMA.S_oeis_a099154
