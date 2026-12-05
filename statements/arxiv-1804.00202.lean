import Mathlib

/-!
# Weighted bound on the Langevin memory coupling

Nathan Glatt-Holtz, David Herzog, Scott McKinley and Hung Nguyen,
*The Generalized Langevin Equation with a power-law memory in a nonlinear
potential well*, the weighted Cauchy–Schwarz bound in the proof of Proposition 11.
https://arxiv.org/abs/1804.00202

For the coefficients cₖ in (2.4), the coupling of the bath coordinates zₖ
into the velocity is absolutely convergent on the weighted phase space (2.8).
Its square is bounded by the weighted bath energy times the convergent
p-series with exponent −(1 + αβ − 2s). Index n represents k = n + 1.
-/

namespace OMA.S_arxiv_1804_00202

noncomputable def index (n : ℕ) : ℝ := (n : ℝ) + 1

noncomputable def bathWeight (s : ℝ) (n : ℕ) : ℝ := index n ^ (-2 * s)

noncomputable def coupling (α β : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (index n ^ (-(1 + α * β)))

theorem main : ∀ (α β s : ℝ), 0 < α → 0 < β → 0 ≤ 2 * s → 2 * s < α * β →
    ∀ z : ℕ → ℝ, Summable (fun n => bathWeight s n * z n ^ 2) →
      Summable (fun n => index n ^ (-(1 + α * β - 2 * s))) ∧
      Summable (fun n => |coupling α β n * z n|) ∧
      (∑' n, coupling α β n * z n) ^ 2 ≤
        (∑' n, index n ^ (-(1 + α * β - 2 * s))) *
          (∑' n, bathWeight s n * z n ^ 2) := by
  sorry

end OMA.S_arxiv_1804_00202
