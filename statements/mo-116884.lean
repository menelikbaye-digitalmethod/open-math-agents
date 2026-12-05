import Mathlib

/-!
# Structure of almost all bipartite graphs

Source: https://mathoverflow.net/questions/116884

Question: Is it true that almost all bipartite graphs of order `2n` have bipartitions of
size `n`?

Answer formalized here: No. For labeled simple graphs on `Fin (2 * n)`, for every `n ≥ 30`,
at most `5/9` of all bipartite graphs admit a balanced `(n, n)` bipartition (in particular,
the proportion of balanced bipartite graphs does not tend to `1` as `n → ∞`).

Conventions taken here:
* Graphs are labeled simple graphs `SimpleGraph (Fin (2 * n))`.
* `IsBipartite G` means there exists a subset `A : Finset (Fin (2 * n))` such that every edge
  of `G` has one endpoint in `A` and one endpoint outside `A`.
* `HasBalancedBipartition G` means there exists such a subset `A` with `A.card = n`.
-/

namespace OMA.S_mo_116884

open scoped Classical

/-- A simple graph on `Fin (2 * n)` is bipartite if there is a vertex subset `A` such that
every edge connects a vertex in `A` to a vertex outside `A`. -/
def IsBipartite {n : ℕ} (G : SimpleGraph (Fin (2 * n))) : Prop :=
  ∃ A : Finset (Fin (2 * n)), ∀ u v, G.Adj u v → (u ∈ A) ≠ (v ∈ A)

/-- A simple graph on `Fin (2 * n)` has a balanced bipartition if it admits a bipartition
`(A, Aᶜ)` with `A.card = n`. -/
def HasBalancedBipartition {n : ℕ} (G : SimpleGraph (Fin (2 * n))) : Prop :=
  ∃ A : Finset (Fin (2 * n)), A.card = n ∧ ∀ u v, G.Adj u v → (u ∈ A) ≠ (v ∈ A)

/-- For every `n ≥ 30`, at most `5/9` of all labeled bipartite graphs on `2n` vertices admit
a balanced `(n, n)` bipartition, refuting the claim that almost all bipartite graphs of order
`2n` have bipartitions of size `n`. -/
theorem main :
    ∀ n : ℕ, 30 ≤ n →
      9 * (Finset.univ.filter (fun G : SimpleGraph (Fin (2 * n)) =>
          HasBalancedBipartition G)).card ≤
      5 * (Finset.univ.filter (fun G : SimpleGraph (Fin (2 * n)) =>
          IsBipartite G)).card := by
  sorry

end OMA.S_mo_116884
