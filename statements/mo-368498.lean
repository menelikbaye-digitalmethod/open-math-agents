import Mathlib

/-!
# What characterizes the incidence matrix of a tripartite hypergraph?

Source: https://mathoverflow.net/questions/368498
Credit: @zarnab222-dev

The question notes that the incidence matrix of a bipartite graph is totally unimodular and then says: their
(tripartite hypergraphs') incidence matrix need not be totally unimodular. For example, consider the hypergraph on
the vertices {1,4,2,5,3,6} with hyperedges {4,5,3}, {4,2,6}, {1,5,6}.
This states that example claim: the hypergraph is tripartite with parts {1,4}, {2,5}, {3,6} (every hyperedge meets
every part in exactly one vertex), and its 6 x 3 integer incidence matrix (rows: vertices 1..6, columns: the three
hyperedges in the order given, entry 1 when the vertex lies in the hyperedge) is not totally unimodular in the sense
of Mathlib's Matrix.IsTotallyUnimodular. Vertex v is encoded as the index v - 1 in Fin 6.
-/

namespace OMA.S_mo_368498

/-- The hyperedges `{4,5,3}`, `{4,2,6}`, `{1,5,6}`, with vertex `v` encoded as `v - 1`. -/
def edges : Fin 3 → Finset (Fin 6) := ![{3, 4, 2}, {3, 1, 5}, {0, 4, 5}]

/-- The parts `{1,4}`, `{2,5}`, `{3,6}`. -/
def parts : Fin 3 → Finset (Fin 6) := ![{0, 3}, {1, 4}, {2, 5}]

/-- The incidence matrix. -/
def inc : Matrix (Fin 6) (Fin 3) ℤ := fun v e => if v ∈ edges e then 1 else 0

theorem main : (∀ e i : Fin 3, (edges e ∩ parts i).card = 1) ∧ ¬ inc.IsTotallyUnimodular := by
  sorry

end OMA.S_mo_368498
