import Mathlib

/-!
# Power comparisons for the Flint Hills terms and series

Source: https://math.stackexchange.com/questions/4906692/the-convergence-of-the-flint-hills-series-vs-the-convergence-of-lim-n-to-inft
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

Two conditional comparisons separate the term-limit question from
the series question. A uniform lower bound C n^s for |sin n| gives
a zero term limit when s > -3/2. The same pointwise comparison
gives summability when s > -1.
-/

namespace OMA.S_mse_4906692

open Filter

noncomputable def term (n : ℕ) : ℝ :=
  1 / ((n : ℝ)^3 * (Real.sin n)^2)

theorem main : ∀ (C s : ℝ) (hC : 0 < C) (h : ∀ n : ℕ, 0 < n → C * (n : ℝ)^s ≤ |Real.sin n|),
    ((-3 / 2 : ℝ) < s → Tendsto term atTop (nhds 0)) ∧
    ((-1 : ℝ) < s → Summable term) := by
  sorry

end OMA.S_mse_4906692
