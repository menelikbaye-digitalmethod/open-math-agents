import Mathlib

namespace OMA.S_arxiv_2511_14514

open SimpleGraph

variable {V : Type*}

/-- A graph is locally irregular when no two adjacent vertices have the same degree. Degrees are
counted as the cardinality of the neighbour set. -/
def LocallyIrregular (H : SimpleGraph V) : Prop :=
  ∀ u v : V, H.Adj u v → (H.neighborSet u).ncard ≠ (H.neighborSet v).ncard

/-- The edge-irregulator number `Ie(G)`: the smallest number of edges of `G` whose deletion
leaves a locally irregular graph (deleting all edges always works on a finite graph). -/
noncomputable def edgeIrregulator (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set (Sym2 V), S ⊆ G.edgeSet ∧ S.ncard = k ∧
    LocallyIrregular (G.deleteEdges S)}

/-- Theorem 10 of Bensmail et al., Graph Irregularity via Edge Deletions (arXiv:2511.14514):
for all `n, m ≥ 1`, the complete bipartite graph `K_{n,m}` has `Ie(K_{n,m}) = 0` if `n ≠ m`,
and `Ie(K_{n,n}) = n`. -/
theorem main :
    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      edgeIrregulator (completeBipartiteGraph (Fin n) (Fin m)) = if n = m then n else 0 := by
  sorry

end OMA.S_arxiv_2511_14514
