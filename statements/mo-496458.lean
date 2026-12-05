import Mathlib

namespace OMA.S_mo_496458

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A point of a realized tree has barycentric support on a vertex or edge.
A tree has no clique of size three, so pairwise adjacency forces this. -/
private abbrev Realization {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {x : Fin n → ℝ // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∀ i j, 0 < x i → 0 < x j → i ≠ j → G.Adj i j}

private structure DrawnTree where
  vertexCount : ℕ
  graph : SimpleGraph (Fin vertexCount)
  isTree : graph.IsTree
  hasEdge : 2 ≤ vertexCount
  draw : Realization graph → Plane
  embedding : Topology.IsEmbedding draw

private def leavesIn (T : DrawnTree) (P : Finset Plane) : Prop :=
  ∀ i : Fin T.vertexCount, (T.graph.neighborSet i).ncard = 1 →
    ∀ x : Realization T.graph, x.val i = 1 → T.draw x ∈ P

/-- MathOverflow 496458 (https://mathoverflow.net/questions/496458/) and
Conjecture 28 of Orientation of good covers (https://arxiv.org/abs/2206.01723).
A family of nontrivial finite trees embedded in the plane with leaves in P
and a unique meeting point for every pair has at most |P| members. -/
theorem main :
    ∀ (P : Finset Plane) (m : ℕ) (T : Fin m → DrawnTree),
      (∀ i, leavesIn (T i) P) →
      (∀ i j, i ≠ j →
        ∃ p : Plane, Set.range (T i).draw ∩ Set.range (T j).draw = {p}) →
      m ≤ P.card := by
  sorry

end OMA.S_mo_496458
