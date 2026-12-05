import Mathlib

/-!
# OEIS A085331: Numbers k such that phi(rev(k)) = k.

Source: https://oeis.org/A085331
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture: sequence is infinite.
-/

namespace OMA.S_oeis_a085331

def rev10 (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 n).reverse

theorem main : {k : ℕ | 0 < k ∧ Nat.totient (rev10 k) = k}.Infinite := by
  sorry

end OMA.S_oeis_a085331
