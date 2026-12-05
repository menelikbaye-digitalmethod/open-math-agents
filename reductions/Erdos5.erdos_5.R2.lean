import FormalConjectures.ErdosProblems.«5»

/-!
# Erdős Problem 5: every `C ≥ 0` is a limit point, from arbitrarily late approximations

The target: for every `C ≥ 0` some strictly increasing sequence `n_i` has
`(p_{n_i+1} - p_{n_i}) / log n_i → C`. `H2` is the approximation core with no subsequence: for
every `C ≥ 0` and all naturals `M, N`, some `n ≥ N` has `|g(n) - C| < 1/(M+1)`. `H1` is the bridge:
`H2` says each approximation holds frequently, so a diagonal extraction gives a strictly increasing
`φ` with `|g(φ i) - C| < 1/(i+1)`, which tends to `C`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos5_erdos_5_R2

open Filter
open scoped Topology

/-- Bridge: arbitrarily late `1/(M+1)`-approximations of `C` give a subsequence converging to `C`. -/
def H1 : Prop :=
  (∀ C : ℝ, 0 ≤ C → ∀ M N : ℕ, ∃ n ≥ N, |Erdos5.normalizedGap n - C| < 1 / ((M : ℝ) + 1)) →
    ∀ C : ℝ, 0 ≤ C →
      ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 C)

/-- Core: for every `C ≥ 0` and all `M, N`, some `n ≥ N` has `|g(n) - C| < 1/(M+1)`. -/
def H2 : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∀ M N : ℕ, ∃ n ≥ N, |Erdos5.normalizedGap n - C| < 1 / ((M : ℝ) + 1)

theorem main : H1 → H2 → type_of% @Erdos5.erdos_5 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos5_erdos_5_R2
