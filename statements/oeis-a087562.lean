import Mathlib

/-!
# A087562: Primes such that the next n successive differences are identical

Source: https://oeis.org/A087562
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Starting from 2, at stage n (n = 1, 2, ...) choose the smallest positive common
difference d_n such that the next n terms obtained by repeatedly adding d_n are
all prime. The successive differences are (1), (2,2), (12,12,12), (60,60,60,60), ...
Conjecture: The sequence is infinite (such a d_n exists for every n >= 1), and
d_n == 0 (mod 30) for all n > 6.
-/

namespace OMA.S_oeis_a087562

/-- The smallest positive difference `d` such that `p + k * d` is prime for all `1 ≤ k ≤ n`. -/
noncomputable def nextDiff (p n : ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → (p + k * d).Prime}

/-- The last prime reached after completing stage `n` (with stage 0 ending at 2). -/
noncomputable def stageEnd : ℕ → ℕ
  | 0 => 2
  | n + 1 =>
      let prev := stageEnd n
      prev + (n + 1) * nextDiff prev (n + 1)

/-- The common difference chosen at stage `n` (`n ≥ 1`). -/
noncomputable def stageDiff (n : ℕ) : ℕ :=
  nextDiff (stageEnd (n - 1)) n

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → (stageEnd (n - 1) + k * d).Prime) ∧
    (∀ n : ℕ, 6 < n → 30 ∣ stageDiff n) := by
  sorry

end OMA.S_oeis_a087562
