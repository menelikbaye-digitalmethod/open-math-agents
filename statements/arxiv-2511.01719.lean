import Mathlib

/-!
# Maximum size of uniquely-dominatable bipartite graphs

Source: G. Koch, D. Narayan, *Maximal bipartite graphs with a unique minimum dominating set*,
https://arxiv.org/abs/2511.01719 (Conjecture 1, v1)
Credit: @SulkBash

## The problem (as the source states it)

A set `D` of vertices is *dominating* if every vertex outside `D` has a neighbour in `D`; the
domination number `γ(G)` is the minimum size of a dominating set. A graph is *uniquely
dominatable* if it has exactly one minimum dominating set.

**Conjecture 1.** Let `G` be a bipartite graph without isolated vertices, with order `n` and
domination number `γ`, and with a unique minimum dominating set. If `γ ≥ 2` and `n ≥ 3γ`, then the
size of `G` is at most
`m(n, γ) = 2γ + 2⌈γ/2⌉⌊γ/2⌋ + min{n - 3γ, 2⌈γ/2⌉ - ⌊γ/2⌋ + 1} (2⌈γ/2⌉ + 1)
  + ∑_{i=1}^{Φ} ((2⌈γ/2⌉ + 1) + ⌈i/2⌉)`,
where `Φ(n, γ) = max(0, n - 3γ - 2⌈γ/2⌉ - ⌊γ/2⌋ + 1)`.

## Formalization notes

* **Graphs.** `G : SimpleGraph (Fin n)` with decidable adjacency; its size is
  `G.edgeFinset.card`. Bipartite means `G.Colorable 2`. No isolated vertices means every vertex
  has a neighbour.
* **Domination.** `IsDominating G D` for `D : Finset (Fin n)`: every vertex is in `D` or adjacent
  to a vertex of `D`. `HasUniqueMinDominatingSet G γ` says that every dominating set has at least
  `γ` elements and there is exactly one dominating set with `γ` elements; together these say
  `γ(G) = γ` and the minimum dominating set is unique.
* **The bound.** With `c = ⌈γ/2⌉ = (γ + 1) / 2` and `f = ⌊γ/2⌋ = γ / 2` (natural division),
  `bound n γ` is the formula above. Since `n ≥ 3γ` and `2c ≥ f`, the subtractions `n - 3γ` and
  `2c - f` are exact, and `Φ = max(0, n + 1 - (3γ + 2c + f))` is the truncated natural subtraction
  `(n + 1) - (3γ + 2c + f)`. The sum over `i = 1, …, Φ` is over `Finset.Icc 1 Φ`, with
  `⌈i/2⌉ = (i + 1) / 2`.
-/

namespace OMA.S_arxiv_2511_01719

/-- `D` dominates `G`: every vertex lies in `D` or has a neighbour in `D`. -/
def IsDominating {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj v u

/-- `γ(G) = γ` and `G` has a unique minimum dominating set. -/
def HasUniqueMinDominatingSet {V : Type*} (G : SimpleGraph V) (γ : ℕ) : Prop :=
  (∀ D : Finset V, IsDominating G D → γ ≤ D.card) ∧
    ∃! D : Finset V, IsDominating G D ∧ D.card = γ

/-- The conjectured bipartite bound `m(n, γ)`. -/
def bound (n γ : ℕ) : ℕ :=
  2 * γ + 2 * ((γ + 1) / 2) * (γ / 2) +
    min (n - 3 * γ) (2 * ((γ + 1) / 2) - γ / 2 + 1) * (2 * ((γ + 1) / 2) + 1) +
    ∑ i ∈ Finset.Icc 1 ((n + 1) - (3 * γ + 2 * ((γ + 1) / 2) + γ / 2)),
      ((2 * ((γ + 1) / 2) + 1) + (i + 1) / 2)

/-- Conjecture 1 of Koch–Narayan: a uniquely-dominatable bipartite graph without isolated
vertices, with `γ ≥ 2` and `n ≥ 3γ`, has at most `m(n, γ)` edges. -/
theorem main :
    ∀ (n γ : ℕ), 2 ≤ γ → 3 * γ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Colorable 2 → (∀ v, ∃ u, G.Adj v u) → HasUniqueMinDominatingSet G γ →
        G.edgeFinset.card ≤ bound n γ := by
  sorry

end OMA.S_arxiv_2511_01719
