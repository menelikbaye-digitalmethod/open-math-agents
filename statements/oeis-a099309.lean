import Mathlib

/-!
# A099309: Numbers n whose k-th arithmetic derivative is nonzero for all k. Complement of A099308.

Source: https://oeis.org/A099309
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Numbers of the form `n = m * p^p` (where `p` is prime) have nonzero k-th arithmetic
derivative for all `k`. It is conjectured that every number whose k-th arithmetic derivative
is nonzero for all `k` eventually reaches a number of the form `m * p^p`.
-/

namespace OMA.S_oeis_a099309

/-- The arithmetic derivative of a natural number. -/
def arithDeriv (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∑ p ∈ n.primeFactors, (n / p) * n.factorization p

theorem main :
    ∀ n : ℕ, (∀ k : ℕ, arithDeriv^[k] n ≠ 0) →
      ∃ k m p : ℕ, Nat.Prime p ∧ 1 ≤ m ∧ arithDeriv^[k] n = m * p ^ p := by
  sorry

end OMA.S_oeis_a099309
