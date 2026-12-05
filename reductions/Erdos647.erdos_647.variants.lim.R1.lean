import FormalConjectures.ErdosProblems.«647»

-- Credit: @Oceanswave

open Filter ArithmeticFunction.sigma

namespace OMA.R_Erdos647_erdos_647_variants_lim_R1

/-- Lossless pure-`ℕ` reduction of Erdős Problem #647 (limit variant):
eliminates `Filter.Tendsto`, `⨆`, `Fin n`, `σ 0`, `ArithmeticFunction.sigma`, and truncated
`ℕ`-subtraction by characterizing `max_{m < n} (τ(m) + m - n) → ∞` as the existence, for every
`M`, of `N` such that every `n ≥ N` admits `m < n` with `n + M ≤ m + m.divisors.card`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, m < n ∧ n + M ≤ m + m.divisors.card) →
  atTop.Tendsto (fun n ↦ ⨆ m : Fin n, σ 0 m + m - n) atTop

/-- Pure-`ℕ` divisor-count excess witness below every large `n`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, m < n ∧ n + M ≤ m + m.divisors.card

theorem main : H1 → H2 → type_of% @Erdos647.erdos_647.variants.lim :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos647_erdos_647_variants_lim_R1
