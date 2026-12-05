import Mathlib

/-!
# A237695: Maximum length of a ±1 sequence of discrepancy n (Erdős Discrepancy Conjecture)

Source: https://oeis.org/A237695
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjecture (Erdős Discrepancy Conjecture): For every `C : ℕ`, the maximum length `a(C)` of
a `±1` sequence of discrepancy at most `C` is finite; equivalently, there exists `N : ℕ`
such that every sequence `f : ℕ → ℤ` taking values in `{-1, 1}` has a homogeneous
arithmetic progression `d, 2d, ..., kd ≤ N` with `|∑_{i=1}^k f(d * i)| > C`.
-/

namespace OMA.S_oeis_a237695

theorem main :
    ∀ C : ℕ, ∃ N : ℕ, ∀ f : ℕ → ℤ, (∀ k : ℕ, f k = 1 ∨ f k = -1) →
      ∃ d k : ℕ, 1 ≤ d ∧ 1 ≤ k ∧ d * k ≤ N ∧
        (C : ℤ) < |∑ i ∈ Finset.Icc 1 k, f (d * i)| := by
  sorry

end OMA.S_oeis_a237695
