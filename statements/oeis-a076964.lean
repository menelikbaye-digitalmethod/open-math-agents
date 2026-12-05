import Mathlib

/-!
# OEIS A076964: a(1) = 3, then a(n) = smallest multiple of the previous term with as many divisors.

Source: https://oeis.org/A076964
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

If the first conjecture in A262981 from Vladimir Letsko is true, then this is also: a(2) = 9, thereafter a(n+1) = least k with a(n) divisors.
-/

namespace OMA.S_oeis_a076964

/-- The sequence A076964 (1-indexed, with `a 0 = 0`). -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | n + 2 => sInf {k : ℕ | 0 < k ∧ a (n + 1) ∣ k ∧ k.divisors.card = a (n + 1)}

/-- Conjecture: `a(2) = 9`, and for all `n ≥ 2`, `a(n + 1)` is the smallest positive integer
with `a(n)` divisors. -/
theorem main :
    a 2 = 9 ∧ ∀ n : ℕ, 2 ≤ n → a (n + 1) = sInf {k : ℕ | 0 < k ∧ k.divisors.card = a n} := by sorry

end OMA.S_oeis_a076964
