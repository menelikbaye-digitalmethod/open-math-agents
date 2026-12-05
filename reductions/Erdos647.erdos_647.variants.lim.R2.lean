import FormalConjectures.ErdosProblems.«647»

open Filter ArithmeticFunction.sigma

namespace OMA.R_Erdos647_erdos_647_variants_lim_R2

/-- Pointwise lower bound for the finite supremum: any witness below `n`
bounds the supremum from below. This is the only place the order structure
of the finite supremum over `Fin n` is used. -/
def H1 : Prop :=
  ∀ n m : ℕ, m < n → ∀ M : ℕ, M ≤ σ 0 m + m - n →
    M ≤ ⨆ k : Fin n, σ 0 (k : ℕ) + (k : ℕ) - n

/-- Upgrade of uniform eventual lower bounds to convergence: once every tail
of the sequence dominates each constant, the sequence tends to infinity.
Pure filter reasoning, no number theory. -/
def H2 : Prop :=
  (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M ≤ ⨆ k : Fin n, σ 0 (k : ℕ) + (k : ℕ) - n) →
  atTop.Tendsto (fun n ↦ ⨆ m : Fin n, σ 0 m + m - n) atTop

/-- Pure arithmetic core: for every bound `M`, every large `n` admits a
witness `m < n` whose divisor count covers the gap `n - m` plus `M`.
This is the open number-theoretic content, equivalent to the first
reduction step up to unfolding `σ 0` as a divisor count. -/
def H3 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, m < n ∧ M ≤ σ 0 m + m - n

theorem main : H1 → H2 → H3 → type_of% @Erdos647.erdos_647.variants.lim := by
  intro h1 h2 h3
  apply h2
  intro M
  obtain ⟨N, hN⟩ := h3 M
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, hmn, hle⟩ := hN n hn
  exact h1 n m hmn M hle

end OMA.R_Erdos647_erdos_647_variants_lim_R2
