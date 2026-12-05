import Mathlib

/-!
# A072532: Smallest prime of the form k*a(n-1) - 1 with k > 1

Source: https://oeis.org/A072532
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

a(0) = 1; for n > 0, a(n) = smallest prime of the form k*a(n-1) - 1 with k > 1.
Conjecture: If a(n) = k*a(n-1) - 1 then k < a(n-1) (for n >= 3).
-/

namespace OMA.S_oeis_a072532

/-- `a 0 = 1`; for `n > 0`, `a n` is the smallest prime of the form `k * a (n - 1) - 1`
with `k > 1`. -/
noncomputable def a : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    sInf { p : ℕ | Nat.Prime p ∧ ∃ k : ℕ, 1 < k ∧ p = k * a n - 1 }

theorem main :
    ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, a n = k * a (n - 1) - 1 → k < a (n - 1) := by
  sorry

end OMA.S_oeis_a072532
