import FormalConjectures.ErdosProblems.«410»

/-!
# Erdős Problem 410: an integer core for `(σ^[k](n))^{1/k} → ∞`

`H2` is the integer core: for `n > 1` and every natural `M`, for all large `k`,
`M^k ≤ σ^[k](n)`. `H1` is the bridge: taking real `k`-th roots, `M = (M^k)^{1/k} ≤ (σ^[k](n))^{1/k}`
for all large `k`; with `M = ⌈b⌉` every real bound `b` is eventually exceeded.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos410_erdos_410_R2

open ArithmeticFunction Filter

/-- Bridge: `M^k ≤ σ^[k](n)` eventually for every `M` gives the `k`-th roots tending to `∞`. -/
def H1 : Prop :=
  (∀ n > 1, ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M ^ k ≤ (sigma 1)^[k] n) →
    ∀ n > 1,
      Tendsto (fun k : ℕ ↦ ((sigma 1)^[k] n : ℝ) ^ (1 / (k : ℝ))) atTop atTop

/-- Integer core: for every `M`, eventually `M^k ≤ σ^[k](n)`. -/
def H2 : Prop :=
  ∀ n > 1, ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M ^ k ≤ (sigma 1)^[k] n

theorem main : H1 → H2 → type_of% @Erdos410.erdos_410 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos410_erdos_410_R2
