import Mathlib

/-!
# Partial sums of the hydrogen-atom Gamma-ratio series

For `n ≥ 1` let `a n = (1/(n + 1/2)) * (Γ(n) / Γ(n + 1/2))^2`. The question
recalls (for the previous series) the recurrence `4 n² a_n = 4 (n-1)² a_{n-1} + a_n`
and the resulting closed form of the partial sums `s_n = ∑_{i=1}^n a_i = 4 n² a_n - 3 a_1`
with `a_1 = 8/(3π)`, so that `s_n = 4 n² a_n - 8/π`.

What is formalized: exactly these two facts, namely the recurrence (stated as
`4 (n+1)² a_{n+1} = 4 n² a_n + a_{n+1}` for all `n ≥ 1`) and the closed form
`∑_{i=1}^n a_i = 4 n² a_n - 8/π` for all `n ≥ 1`. What is NOT formalized: the limit
`s = 4 - 8/π` (which needs `n² a_n → 1`) and the actual question, the sum of the
new series `∑ (n - 1/2)/n * (Γ(n)/Γ(n + 1/2))^4`, which is left open.

Source: https://mathoverflow.net/questions/266525

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_266525

/-- `a n = 1/(n + 1/2) * (Γ(n)/Γ(n + 1/2))^2` as in the question. -/
noncomputable def a (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1 / 2) * (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2)) ^ 2

theorem main :
    (∀ n : ℕ, 1 ≤ n → 4 * ((n : ℝ) + 1) ^ 2 * a (n + 1) = 4 * (n : ℝ) ^ 2 * a n + a (n + 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∑ i ∈ Finset.Icc 1 n, a i = 4 * (n : ℝ) ^ 2 * a n - 8 / Real.pi) := by
  sorry

end OMA.S_mo_266525
