import Mathlib

/-!
# A077362: Largest n-digit prime whose external digits as well as internal digits form a prime, or 0 if no such number exists.

Source: https://oeis.org/A077362
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture: no entry is zero for n > 2.
Conjecture: each term after the first two terms ends with 7.
-/

namespace OMA.S_oeis_a077362

/-- An `n`-digit prime whose external digits and internal digits both form primes. -/
def isGoodPrime (n p : ℕ) : Prop :=
  p.Prime ∧
  10 ^ (n - 1) ≤ p ∧ p < 10 ^ n ∧
  (10 * (p / 10 ^ (n - 1)) + p % 10).Prime ∧
  ((p % 10 ^ (n - 1)) / 10).Prime

/-- Largest `n`-digit good prime, or `0` if none exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup { p : ℕ | isGoodPrime n p }

theorem main :
    ∀ n : ℕ, 2 < n → a n ≠ 0 ∧ a n % 10 = 7 := by sorry

end OMA.S_oeis_a077362
