import Mathlib

/-!
# A non-Gaussian sum of two Poisson chaoses with Gaussian second and fourth moments

Source: https://arxiv.org/abs/2509.03065, Proposition (label `thm:counterexample`), in the
subsection "A counterexample when (assump2) is not satisfied" (Charles-Philippe Diez, Luís da
Maia and Ivan Nourdin, "Mathematical research with GPT-5: a Malliavin-Stein experiment")

Let `N_A` be Poisson distributed with mean `1`, `U = N_A - 1`, `V = (N_A - 1)^2 - N_A`, and for
`α ∈ ℝ` let `S_α = c(α) (U + α V)` with `c(α) = 1 / √(1 + 2α²)`. The proposition: there is
`α_*` with `E[S_{α_*}^2] = 1` and `E[S_{α_*}^4] = 3` while `S_{α_*}` is not Gaussian; in fact
`E[S_{α_*}^3] ≠ 0`. Stated here: the existence of `α` with these three moment conditions (the
last one is the paper's reason why `S_{α_*}` is not Gaussian).

Conventions: the law of `N_A` is `ProbabilityTheory.poissonMeasure 1` on `ℕ`, `S α n` is the
value of `S_α` when `N_A = n`, and `E[S_α^k]` is `∫ n, S α n ^ k ∂(poissonMeasure 1)`.
(The paper's table of mixed moments prints `E[U²V] = 6` and `E[UV²] = 12`; the true values
are `2` and `4`, and its formulas for `E[S_α^4]` and `E[S_α^3]` use the true values.)

Credit: @yhay81

Not stated: the paper's quantitative fourth moment theorems on Wiener and Poisson chaoses.
-/

namespace OMA.S_arxiv_2509_03065

open ProbabilityTheory

/-- `S_α = (1 + 2α²)^{-1/2} (U + α V)` with `U = n - 1`, `V = (n - 1)^2 - n`. -/
noncomputable def S (α : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (1 + 2 * α ^ 2))⁻¹ * (((n : ℝ) - 1) + α * (((n : ℝ) - 1) ^ 2 - n))

theorem main : ∃ α : ℝ,
    ∫ n, S α n ^ 2 ∂(poissonMeasure 1) = 1 ∧
    ∫ n, S α n ^ 4 ∂(poissonMeasure 1) = 3 ∧
    ∫ n, S α n ^ 3 ∂(poissonMeasure 1) ≠ 0 := by
  sorry

end OMA.S_arxiv_2509_03065
