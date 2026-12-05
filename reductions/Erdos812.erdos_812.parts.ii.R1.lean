import FormalConjectures.ErdosProblems.«812»

open Combinatorics Filter

namespace OMA.R_Erdos812_erdos_812_parts_ii_R1

/-- Proving two-color Ramsey finiteness, monotonicity `R(n) ≤ R(n + 1)`, and equivalence between
2-uniform hypergraph colorings and simple graphs eliminates `hypergraphRamsey`, `sInf`, `ℝ`, and
`≫`, reducing Erdős Problem 812(ii) to pure-`ℕ` graph-Ramsey quadratic-gap witnesses
`k * R(n) + n ^ 2 ≤ k * R(n + 1)`. -/
def H1 : Prop :=
  (∃ k N : ℕ, 1 ≤ k ∧ ∀ n : ℕ, N ≤ n → ∃ m : ℕ,
      (∀ G : SimpleGraph (Fin m), ∃ S : Finset (Fin m), S.card = n ∧
        ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v))) ∧
      ∀ M : ℕ, k * M < k * m + n ^ 2 →
        ∃ H : SimpleGraph (Fin M), ∀ T : Finset (Fin M), T.card = n + 1 →
          (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ¬ H.Adj u v) ∧ (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ H.Adj u v)) →
  (fun n : ℕ ↦ (hypergraphRamsey 2 (n + 1) : ℝ) - (hypergraphRamsey 2 n : ℝ)) ≫
    (fun n : ℕ ↦ (n : ℝ) ^ 2)

/-- There exist `k ≥ 1` and `N` such that for all `n ≥ N`, some `m` forces a monochromatic
`n`-clique or `n`-independent set in every graph on `Fin m`, while every `M` with
`k * M < k * m + n ^ 2` admits a graph on `Fin M` avoiding both `(n+1)`-cliques and
`(n+1)`-independent sets. -/
def H2 : Prop :=
  ∃ k N : ℕ, 1 ≤ k ∧ ∀ n : ℕ, N ≤ n → ∃ m : ℕ,
    (∀ G : SimpleGraph (Fin m), ∃ S : Finset (Fin m), S.card = n ∧
      ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v))) ∧
    ∀ M : ℕ, k * M < k * m + n ^ 2 →
      ∃ H : SimpleGraph (Fin M), ∀ T : Finset (Fin M), T.card = n + 1 →
        (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ¬ H.Adj u v) ∧ (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ H.Adj u v)

theorem main : H1 → H2 → type_of% @Erdos812.erdos_812.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos812_erdos_812_parts_ii_R1
