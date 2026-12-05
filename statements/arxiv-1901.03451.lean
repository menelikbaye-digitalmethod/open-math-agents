import Mathlib

/-!
# Edges between the two neighborhoods of a regular tournament vertex

Thomas Fleming and Joel Foisy, *Intrinsic linking and knotting in tournaments*,
Section 2, edge count in the maximum indegree three case of Theorem 2.2.
https://arxiv.org/abs/1901.03451

In a regular seven-vertex tournament, split the six other vertices into
the in-neighbors and out-neighbors of vertex 7. There are exactly three
edges from its in-neighbors to its out-neighbors. Vertex 7 is represented
by 0, and an edge weight of one records its direction.
-/

namespace OMA.S_arxiv_1901_03451

open Finset

theorem main :
    ∀ (edge : Fin 7 → Fin 7 → ℕ),
      (∀ v, edge v v = 0) →
      (∀ u v, u ≠ v → edge u v + edge v u = 1) →
      (∀ v, (∑ u, edge u v) = 3) →
      (∀ u ∈ ({1, 4, 5} : Finset (Fin 7)), edge u 0 = 1) →
      (∀ v ∈ ({2, 3, 6} : Finset (Fin 7)), edge 0 v = 1) →
      (∑ u ∈ ({1, 4, 5} : Finset (Fin 7)),
        ∑ v ∈ ({2, 3, 6} : Finset (Fin 7)), edge u v) = 3 := by
  sorry

end OMA.S_arxiv_1901_03451
