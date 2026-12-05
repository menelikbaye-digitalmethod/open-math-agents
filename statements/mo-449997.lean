import Mathlib

/-!
# Rigid graphs in the plane and the edge-doubling criterion

Source: https://mathoverflow.net/questions/449997

The question quotes three results from Lovász, Graphs and Geometry (p. 272):

* Theorem 1: a graph `G` on `n` vertices is rigid in the plane if and only if for every decomposition
  `G = G₁ ∪ ⋯ ∪ G_k` into the union of graphs with at least one edge, `∑ᵢ (2|V(Gᵢ)| - 3) ≥ 2n - 3`,
  where `V(Gᵢ)` is the set of vertices of `Gᵢ`.
* Theorem 2: a multigraph on `n` nodes contains `k` edge-disjoint spanning trees if and only if for
  every partition `𝒫` of its vertex set the number of edges joining different classes is at least
  `k(|𝒫| - 1)`.
* Corollary (stated without proof in the book): a graph is rigid in the plane if and only if every
  graph obtained by doubling an edge of `G` contains two edge disjoint spanning trees.

The asker wants to see how the Corollary follows from Theorems 1 and 2.  The formal claim `main` below
is the Corollary itself, for every finite simple graph, with 'rigid in the plane' given by the
characterization of Theorem 1 and 'contains two edge disjoint spanning trees' taken literally.

Conventions and reading choices.

* Graphs.  A graph is a finite simple graph `G : SimpleGraph (Fin n)`; `n` is its number of vertices and
  the claim quantifies over all `n` and all `G` (every finite vertex type is equivalent to some
  `Fin n`).  Multigraphs occur only through the doubling of an edge.
* Rigidity.  Theorem 1 is the characterization of rigidity given in the question, and the question asks
  how the Corollary follows from it, so its right-hand side is the definition `IsRigidInPlane`.  A
  decomposition `G = G₁ ∪ ⋯ ∪ G_k` is a finite family (`k ≥ 0`) `H : Fin k → SimpleGraph V` of graphs
  each with at least one edge whose union (supremum) is `G`; the pieces may overlap (restricting to
  edge-disjoint pieces gives the same condition).  The graph `Gᵢ` is the subgraph formed by its edges,
  so its vertex set `V(Gᵢ)` is the set of endpoints of its edges (`SimpleGraph.support`).  The
  inequality is read in `ℤ` and `n = Fintype.card V`.  For `n = 0, 1` the condition holds trivially
  (only the empty decomposition exists, and `2n - 3 < 0`), for an edgeless graph on `n ≥ 2` vertices it
  fails (`0 < 2n - 3`).
* Multigraphs.  A loopless multigraph on `V` is given by its edge multiplicities `m : Sym2 V → ℕ`.
  `doubled G e` has multiplicity `1` on each edge of `G` and one extra copy of `e`, so multiplicity `2`
  on `e` when `e` is an edge of `G`.
* Spanning trees.  A spanning tree is a `SimpleGraph.IsTree` on the whole vertex type `V`.  Two spanning
  trees `T₁, T₂` are edge-disjoint in the multigraph `m` when every possible edge `f` is used by them
  at most `m f` times in total: an edge of multiplicity `1` lies in at most one of the trees, an edge of
  multiplicity `2` may lie in both (one copy each).  A tree never uses two parallel copies, so this is
  the usual notion of edge-disjoint spanning trees of a multigraph.
* The quantifier 'every graph obtained by doubling an edge of `G`' ranges over the edges `e` of `G`;
  for a graph without edges there is no such graph and the condition holds vacuously, exactly as in the
  literal sentence of the Corollary.
-/

namespace OMA.S_mo_449997

/-- Theorem 1's condition, taken as the definition of 'rigid in the plane': for every decomposition
`G = G₁ ∪ ⋯ ∪ G_k` into graphs with at least one edge, `∑ᵢ (2|V(Gᵢ)| - 3) ≥ 2n - 3`, where `n` is the
number of vertices of `G` and `V(Gᵢ)` is the set of vertices lying on an edge of `Gᵢ`.  The
decomposition is the family `H`, its union is the supremum `⨆ i, H i`; the arithmetic is in `ℤ`. -/
def IsRigidInPlane {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (k : ℕ) (H : Fin k → SimpleGraph V),
    (∀ i, (H i).edgeSet.Nonempty) → (⨆ i, H i) = G →
      2 * (Fintype.card V : ℤ) - 3 ≤ ∑ i, (2 * ((H i).support.ncard : ℤ) - 3)

open Classical in
/-- The edge multiplicities of the multigraph obtained from `G` by doubling the edge `e`:
one copy of every edge of `G`, plus one more copy of `e`. -/
noncomputable def doubled {V : Type*} (G : SimpleGraph V) (e : Sym2 V) : Sym2 V → ℕ :=
  fun f => (if f ∈ G.edgeSet then 1 else 0) + (if f = e then 1 else 0)

open Classical in
/-- The loopless multigraph with edge multiplicities `m` contains two edge-disjoint spanning trees:
there are trees `T₁`, `T₂` on the whole vertex set such that every possible edge `f` is used by `T₁` and
`T₂` together at most `m f` times. -/
def HasTwoEdgeDisjointSpanningTrees {V : Type*} (m : Sym2 V → ℕ) : Prop :=
  ∃ T₁ T₂ : SimpleGraph V, T₁.IsTree ∧ T₂.IsTree ∧
    ∀ f : Sym2 V, (if f ∈ T₁.edgeSet then 1 else 0) + (if f ∈ T₂.edgeSet then 1 else 0) ≤ m f

/-- The Corollary: a graph is rigid in the plane if and only if every graph obtained by doubling an
edge of `G` contains two edge-disjoint spanning trees. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    IsRigidInPlane G ↔ ∀ e ∈ G.edgeSet, HasTwoEdgeDisjointSpanningTrees (doubled G e) := by
  sorry

end OMA.S_mo_449997
