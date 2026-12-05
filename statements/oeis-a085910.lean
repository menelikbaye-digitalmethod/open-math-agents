import Mathlib

/-!
A085910: a(n) = smallest prime(k) not equal to prime(n) and not included earlier, such that A001223(k) = A001223(n); i.e., prime(k+1) - prime(k) = prime(n+1) - prime(n).

Source: https://oeis.org/A085910
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjecture: a rearrangement of odd primes for n > 1.
-/

namespace OMA.S_oeis_a085910

noncomputable def primeGap (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k

noncomputable def a : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    sInf {q : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≠ n + 1 ∧ q = Nat.nth Nat.Prime k ∧
      primeGap k = primeGap (n + 1) ∧ ∀ i : Fin n, a (i.val + 1) ≠ q}

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {q : ℕ | q.Prime ∧ q ≠ 2} := by
  sorry

end OMA.S_oeis_a085910
