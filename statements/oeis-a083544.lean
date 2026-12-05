import Mathlib

/-!
# A083544: a(n) = maximal value of the sum of Mobius function values over a block of n consecutive natural numbers.

Source: https://oeis.org/A083544
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Let Q(M, k) denote the numbers of integers between M+1 and M+k (inclusive) that are not divisible by the square of any prime <= sqrt(k). Let Q^+(k) = max_M Q(M,k). I expect that the sum of mu(n) over n = M+1..M+k can be as large as Q^+(k) and as small as -Q^+(k).
-/

namespace OMA.S_oeis_a083544

open Classical in
noncomputable def Q (M k : ℕ) : ℕ :=
  ((Finset.Icc (M + 1) (M + k)).filter (fun n => ∀ p : ℕ, Nat.Prime p → p ^ 2 ≤ k → ¬ (p ^ 2 ∣ n))).card

noncomputable def QPlus (k : ℕ) : ℕ :=
  sSup {q : ℕ | ∃ M : ℕ, q = Q M k}

theorem main :
    ∀ k : ℕ, 1 ≤ k →
      (∃ M : ℕ, (∑ n ∈ Finset.Icc (M + 1) (M + k), ArithmeticFunction.moebius n) = (QPlus k : ℤ)) ∧
      (∃ M : ℕ, (∑ n ∈ Finset.Icc (M + 1) (M + k), ArithmeticFunction.moebius n) = -(QPlus k : ℤ)) := by
  sorry

end OMA.S_oeis_a083544
