import Mathlib

/-!
# Growth of a partial Dirichlet-type sum on the line `σ + i n`

Source: https://mathoverflow.net/questions/215726

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For `1/2 < σ < 1` the question considers `f(n) = |1 + 2^{-(σ+in)} + ... + n^{-(σ+in)}|`. Its goal
is the bound `f(n) = O(log n)`, which the asker is not sure is true. The question also says that
bounds like `O(n^{1-σ})` are simple to prove. This file formalizes only that simple bound
stated in the question (not the `O(log n)` goal): for every `σ` with `1/2 < σ < 1` there is a
constant `C > 0` with `|∑_{k=1}^n k^{-(σ+in)}| ≤ C n^{1-σ}` for all `n ≥ 1`.
-/

namespace OMA.S_mo_215726

theorem main : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ‖∑ k ∈ Finset.Icc 1 n, 1 / ((k : ℂ) ^ ((σ : ℂ) + (n : ℂ) * Complex.I))‖
      ≤ C * (n : ℝ) ^ (1 - σ) := by sorry

end OMA.S_mo_215726
