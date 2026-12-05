import Mathlib

/-!
# A081699: Catalan-Dickson conjecture on aliquot sequences

Source: https://oeis.org/A081699
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

k-tuple abundance record-holders.
Catalan-Dickson conjecture: for all n, the aliquot sequence n, s(n), s(s(n)), ...
either terminates at 0 or is periodic.
-/

namespace OMA.S_oeis_a081699

def s (n : ℕ) : ℕ :=
  ∑ d ∈ Nat.properDivisors n, d

theorem main :
    ∀ n : ℕ,
      (∃ k : ℕ, s^[k] n = 0) ∨
      (∃ k p : ℕ, 0 < p ∧ ∀ m : ℕ, k ≤ m → s^[m + p] n = s^[m] n) := by
  sorry

end OMA.S_oeis_a081699
