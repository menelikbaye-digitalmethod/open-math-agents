import FormalConjectures.ErdosProblems.«385»

/-!
# Erdős Problem 385 (`F(n) ≥ n + (1 - o(1))√n`): an integer core

The target asks for a real error `e(n) → 0` with `n + (1 - e(n))√n ≤ F(n)` for every `n`.
`H2` is the integer core: for every `j ≥ 1`, eventually `n ≤ F(n)` and
`(j - 1)^2 n ≤ j^2 (F(n) - n)^2`, i.e. `F(n) - n ≥ (1 - 1/j)√n`, with natural numbers only.
`H1` is the bridge: `e(n) = max (1 - (F(n) - n)/√n) 0` satisfies the inequality for every `n`
and `0 ≤ e(n) ≤ 1/j` eventually, so `e = o(1)`.
-/

-- Credit: @dogaozden

open Filter Asymptotics

namespace OMA.R_Erdos385_erdos_385_variants_lb_R2

/-- Bridge: the squared integer lower bound gives `F(n) ≥ n + (1 - o(1))√n`. -/
def H1 : Prop :=
  (∀ j : ℕ, 1 ≤ j → ∃ N : ℕ, ∀ n ≥ N,
      n ≤ Erdos385.F n ∧ (j - 1) ^ 2 * n ≤ j ^ 2 * (Erdos385.F n - n) ^ 2) →
    ∃ (e : ℕ → ℝ) (he : e =o[atTop] (1 : ℕ → ℝ)), ∀ n, n + (1 - e n) * √n ≤ Erdos385.F n

/-- Integer core: eventually `n ≤ F(n)` and `(j-1)^2 n ≤ j^2 (F(n)-n)^2`, for every `j ≥ 1`. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ N : ℕ, ∀ n ≥ N,
    n ≤ Erdos385.F n ∧ (j - 1) ^ 2 * n ≤ j ^ 2 * (Erdos385.F n - n) ^ 2

theorem main : H1 → H2 → type_of% @Erdos385.erdos_385.variants.lb := fun h1 h2 => h1 h2

end OMA.R_Erdos385_erdos_385_variants_lb_R2
