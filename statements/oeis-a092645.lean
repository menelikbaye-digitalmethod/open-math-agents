import Mathlib

/-!
# A092645: Number of consecutive prime runs of just 4 primes congruent to 1 mod 4 below 10^n.

Source: https://oeis.org/A092645
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture: a(n) ~ 10^n / (64 log 10 * n).
-/

namespace OMA.S_oeis_a092645

noncomputable def a (n : ℕ) : ℕ :=
  ({k : ℕ | Nat.nth Nat.Prime (k + 3) < 10 ^ n ∧
    (∀ j < 4, Nat.nth Nat.Prime (k + j) % 4 = 1) ∧
    (k = 0 ∨ Nat.nth Nat.Prime (k - 1) % 4 ≠ 1) ∧
    Nat.nth Nat.Prime (k + 4) % 4 ≠ 1}).ncard

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (10 : ℝ) ^ n / (64 * Real.log 10 * (n : ℝ))) := by
  sorry

end OMA.S_oeis_a092645
