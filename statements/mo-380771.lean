import Mathlib

/-!
# Graph of the optimal spanning trees of a complete weighted graph

Source: https://mathoverflow.net/questions/380771 (Manfred Weis, 9 January 2021)
Credit: @sobrien032

Question (MathOverflow 380771).

> what is known about the connectivity of graph $H$, whose vertices are the optimal elements of
> $\lbrace\mathcal{T}_i\rbrace$, i.e. the optimal elements from the sets of isomorphic spanning
> trees of $G$, if the edges of $H$ resemble pairs of these optimal spanning trees, whose union of
> edges contains exactly one cycle.
>
> The question boils down to as to whether these optimal spanning trees are mutually reachable by a
> series of edge-swaps that resemble transitons between non-isomorphic optimal spanning trees of $G$
> or put the opposite way, whether there are pairs of these optimal spanning trees that are only
> reachable via sequences of edge-swaps that also contain non-optimal spanning trees with an
> "intermediate" topology.

`main` states the affirmative answer: for every finite complete weighted graph, all vertices of
`H` are mutually reachable.

Conventions:
* The ambient graph is the complete simple graph on a finite vertex type `V`. Every
  `SimpleGraph V` is a spanning subgraph of it. Its undirected edges are unordered pairs
  of distinct vertices. The real weight function on `Sym2 V` is used only on such pairs.
* A spanning tree is a graph on `V` satisfying `SimpleGraph.IsTree`. Its cost is the sum of its
  edge weights. Two trees have the same unlabeled shape when there is a graph isomorphism
  between them. A tree is optimal if it minimizes cost within its shape; every tied
  minimizer is included as a separate labeled tree.
* The first paragraph's edge rule defines adjacency in `H`: the union of two distinct trees
  has exactly one simple undirected cycle. Cycles are identified by their unordered edge sets,
  so changing the starting point or direction of a walk does not change the cycle.
  The four-vertex counterexample has a unique minimizer in each shape, so the same obstruction
  holds if one also requires each move to change shape or chooses one minimizer per shape.
* `Preconnected` is the mutual reachability asked for in the last paragraph. It agrees with
  connectivity when `H` has a vertex, and the pairwise condition is vacuous if there are
  no spanning trees. The broader request for what is known is expressed by the precise
  yes/no reachability question the post identifies.
-/

namespace OMA.S_mo_380771

/-- The sum of the real weights on the (undirected) edges of a spanning subgraph. -/
noncomputable def totalWeight {V : Type*} [Fintype V]
    (w : Sym2 V → ℝ) (T : SimpleGraph V) : ℝ :=
  ∑ e ∈ T.edgeSet.toFinite.toFinset, w e

/-- A minimum-weight labeled spanning tree within its unlabeled isomorphism class. -/
def IsOptimal {V : Type*} [Fintype V] (w : Sym2 V → ℝ) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∀ U : SimpleGraph V, U.IsTree → Nonempty (T ≃g U) →
    totalWeight w T ≤ totalWeight w U

/-- Existence and uniqueness of the edge set of a simple undirected cycle. -/
def HasOneCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃! C : Set (Sym2 V), ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ {e | e ∈ p.edges} = C

/-- The graph on the within-shape optimal spanning trees of the complete graph. -/
def optimalGraph {V : Type*} [Fintype V] (w : Sym2 V → ℝ) :
    SimpleGraph {T : SimpleGraph V // IsOptimal w T} where
  Adj T U := T ≠ U ∧ HasOneCycle (T.val ⊔ U.val)
  symm := ⟨fun {T U} h => ⟨h.1.symm, sup_comm T.val U.val ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- All within-shape optimal spanning trees are mutually reachable by one-cycle moves. -/
theorem main : ∀ (V : Type) [Fintype V] (w : Sym2 V → ℝ), (optimalGraph w).Preconnected := by
  sorry

end OMA.S_mo_380771
