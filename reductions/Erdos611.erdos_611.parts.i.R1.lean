import FormalConjectures.ErdosProblems.«611»

-- Credit: @Oceanswave

open Filter

namespace OMA.R_Erdos611_erdos_611_parts_i_R1

/-- Lossless pure-`ℕ` rational-threshold reduction of Erdős Problem #611(i):
replaces real parameters `c, ε > 0` by positive integers `k, m` (`1 / k` and `1 / m`), unfolds
`AllMaximalCliquesAtLeast`, `cliqueSizes`, `cliqueTransversalNumber`, `sInf`, and
`Filter.Eventually` directly into explicit maximal cliques and hitting sets in `Finset (Fin n)`. -/
def H1 : Prop :=
  (∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
      (∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
        (∀ w : Fin n, w ∉ S → ∃ u ∈ S, ¬ G.Adj w u) → n ≤ k * S.card) →
      ∃ T : Finset (Fin n), m * T.card ≤ n ∧
        ∀ S : Finset (Fin n), 2 ≤ S.card → (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
          (∀ w : Fin n, w ∉ S → ∃ u ∈ S, ¬ G.Adj w u) → (T ∩ S).Nonempty) →
  ∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    Erdos611.AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
      (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ)

/-- Pure-`ℕ` maximal-clique transversal density bound over `Fin n`. -/
def H2 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
    (∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
      (∀ w : Fin n, w ∉ S → ∃ u ∈ S, ¬ G.Adj w u) → n ≤ k * S.card) →
    ∃ T : Finset (Fin n), m * T.card ≤ n ∧
      ∀ S : Finset (Fin n), 2 ≤ S.card → (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
        (∀ w : Fin n, w ∉ S → ∃ u ∈ S, ¬ G.Adj w u) → (T ∩ S).Nonempty

theorem main : H1 → H2 → type_of% @Erdos611.erdos_611.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos611_erdos_611_parts_i_R1
