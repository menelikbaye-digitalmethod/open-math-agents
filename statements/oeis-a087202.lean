import Mathlib

/-!
# OEIS A087202: a(n) is the smallest m such that m > A037153(n) and n! + m is prime.

Source: https://oeis.org/A087202
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture: For n > 1, a(n) is prime (compare the conjecture about A037153).
-/

namespace OMA.S_oeis_a087202

noncomputable def firstM (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 < m ∧ (Nat.factorial n + m).Prime}

noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | firstM n < m ∧ (Nat.factorial n + m).Prime}

theorem main : ∀ n : ℕ, 1 < n → (a n).Prime := by
  sorry

end OMA.S_oeis_a087202
