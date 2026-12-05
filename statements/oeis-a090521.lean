import Mathlib

/-!
# A090521: Least k such that floor(n! / k) is prime

Source: https://oeis.org/A090521
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Least k such that floor(n! / k) is prime.
Conjecture: There exists a number k such that for all n > k, a(n) is prime.
(Note: an opposing conjecture in the OEIS entry states there are infinitely
many composite terms in this sequence.)
-/

namespace OMA.S_oeis_a090521

/-- Least k > 0 such that floor(n! / k) is prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Nat.Prime (Nat.factorial n / k)}

theorem main :
    ∃ k : ℕ, ∀ n : ℕ, k < n → Nat.Prime (a n) := by
  sorry

end OMA.S_oeis_a090521
