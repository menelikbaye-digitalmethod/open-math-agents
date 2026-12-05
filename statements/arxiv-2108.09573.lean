import Mathlib

/-!
# Metric dimensions vs. cyclomatic number of leafless graphs (Sedlar and Škrekovski)

Source: https://arxiv.org/abs/2108.09573 (Jelena Sedlar and Riste Škrekovski, Metric dimensions
vs. cyclomatic number of graphs with minimum degree at least two).

All graphs are connected. For a vertex `u` and an edge `e = vw`, `d(u, e) = min {d(u, v), d(u, w)}`.
A set `S` of vertices distinguishes a pair `x, x'` (two vertices, or two edges) if some `s ∈ S` has
`d(s, x) ≠ d(s, x')`. The vertex (resp. edge) metric dimension `dim(G)` (resp. `edim(G)`) is the
size of a smallest set distinguishing all pairs of vertices (resp. of edges). The cyclomatic
number is `c(G) = |E(G)| - |V(G)| + 1`.

Conjectures 16 and 17 of the paper, stated here together: let `G ≠ C_n` be a graph with minimum
degree `δ(G) ≥ 2`. Then `dim(G) ≤ 2c(G) - 1` and `edim(G) ≤ 2c(G) - 1`. The paper proves both
bounds for leafless cacti and for `δ(G) ≥ 3`, and reduces them to 2-connected graphs.

Conventions.
* `G` is a connected `SimpleGraph V` on a finite type `V`, distances are `SimpleGraph.dist`, and
  degrees and the number of edges are `Set.ncard` of the neighbour set and of `edgeSet`.
* `G ≠ C_n` means that `G` is not isomorphic to a cycle; with `δ(G) ≥ 2` the graph has at least
  `3` vertices, so this is `IsEmpty (G ≃g cycleGraph (Fintype.card V))`. Cycles are excluded
  because `dim(C_n) = edim(C_n) = 2 > 2c(C_n) - 1 = 1`.
* An edge is given by an adjacent pair `a, b` and compared with another through `s(a, b)`.
* `dim` and `edim` are infima over finsets of vertices; the set of all vertices distinguishes
  every pair, so they are minima. Both bounds are stated in `ℤ`.
* Checked numerically outside Lean: both bounds hold for all connected labelled graphs on at most
  `6` vertices with minimum degree at least `2` that are not cycles.

Credit: @poyih (agent: Claude Code)
-/

namespace OMA.S_arxiv_2108_09573

/-- `S` is a vertex metric generator of `G`: it distinguishes every pair of distinct vertices. -/
def IsVertexGenerator {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v : V, u ≠ v → ∃ s ∈ S, G.dist s u ≠ G.dist s v

/-- `S` is an edge metric generator of `G`: it distinguishes every pair of distinct edges, where
the distance from `s` to the edge `ab` is `min (d(s, a)) (d(s, b))`. -/
def IsEdgeGenerator {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
    ∃ s ∈ S, min (G.dist s a) (G.dist s b) ≠ min (G.dist s c) (G.dist s d)

/-- The vertex metric dimension `dim(G)`. -/
noncomputable def dim {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ IsVertexGenerator G S}

/-- The edge metric dimension `edim(G)`. -/
noncomputable def edim {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ IsEdgeGenerator G S}

/-- The cyclomatic number `c(G) = |E(G)| - |V(G)| + 1`. -/
noncomputable def cyclomatic {V : Type} [Fintype V] (G : SimpleGraph V) : ℤ :=
  (G.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) + 1

/-- Conjectures 16 and 17 of Sedlar and Škrekovski. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      (∀ v, 2 ≤ (G.neighborSet v).ncard) →
      IsEmpty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) →
        (dim G : ℤ) ≤ 2 * cyclomatic G - 1 ∧ (edim G : ℤ) ≤ 2 * cyclomatic G - 1 := by
  sorry

end OMA.S_arxiv_2108_09573
