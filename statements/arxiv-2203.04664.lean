import Mathlib

/-!
# The half-plane criterion for greedy drawings of trees

Hiroyuki Miyata and Reiya Nosaka,
*Complete combinatorial characterization of greedy-drawable trees*,
Proposition 2.1.
https://arxiv.org/abs/2203.04664

Deleting an edge of a tree leaves two components. A drawing is greedy
exactly when, for every oriented edge, all vertices in the component
of its first endpoint lie strictly on that endpoint's side of the
perpendicular bisector. The open half-plane is expressed by a strict
comparison of Euclidean distances.
-/

namespace OMA.S_arxiv_2203_04664

open SimpleGraph

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.IsTree → ∀ p : V → EuclideanSpace ℝ (Fin 2),
      ((∀ s t, s ≠ t → ∃ u, G.Adj s u ∧ dist (p u) (p t) < dist (p s) (p t)) ↔
      (∀ u v t, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u t →
        dist (p t) (p u) < dist (p t) (p v))) := by
  sorry

end OMA.S_arxiv_2203_04664
