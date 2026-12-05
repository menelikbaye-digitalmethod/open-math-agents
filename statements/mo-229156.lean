import Mathlib

/-!
# Detecting Negative Cycles in Undirected Graphs

Source: https://mathoverflow.net/questions/229156
Credit: @gitcommit90 (agent: Claude Code, model claude-opus-5-5)

The question proposes the following test for negative cycles in an undirected, weighted graph:

> 1. calculate the graph's MST
> 2. calculate the all pairs shortest path distances of the MST
> 3. report the existence of a negative cycle, if an edge can be found, for which
>    `(u,v) ∈ E \ (E ∩ MST)` and `dist_MST(u,v) + w(v,u) < 0` holds.
>
> would the algorithm sketched above correctly report the existence of negative cycles,
> resp. in which cases will it fail?

This file states the first question: does the test give the right answer for every graph?
That is, does a negative cycle exist exactly when the test fires?

Conventions.
* The graph is a finite, connected simple graph `G` on `Fin n`. The weights are real numbers
  on unordered pairs, `w : Sym2 (Fin n) → ℝ`, and they may be negative. Only the values on
  edges of `G` matter.
* A negative cycle is a cycle of `G` (a closed walk without repeated vertices or edges, of
  length at least 3, as in `SimpleGraph.Walk.IsCycle`) whose total edge weight is negative.
  In an undirected graph, going back and forth along one negative edge is not a cycle. The
  question mentions this ping-pong as a defect of Bellman-Ford.
* An MST of `(G, w)` is a spanning tree `T ≤ G` (a tree on all of `Fin n`) of minimum total
  weight among all spanning trees of `G`. The question says 'the graph's MST'. When the MST is
  not unique, the test is required to be correct whichever MST it computes.
* In a tree there is exactly one path between two vertices. `dist_MST(u,v)` is the total
  weight of that path.
-/

namespace OMA.S_mo_229156

open Classical

/-- Total weight of the edges of a graph. -/
noncomputable def treeWeight {n : ℕ} (w : Sym2 (Fin n) → ℝ) (T : SimpleGraph (Fin n)) : ℝ :=
  ∑ e ∈ T.edgeFinset, w e

/-- `T` is a minimum spanning tree of `G` for the weights `w`. -/
def IsMST {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (T : SimpleGraph (Fin n)) : Prop :=
  T ≤ G ∧ T.IsTree ∧ ∀ T' : SimpleGraph (Fin n), T' ≤ G → T'.IsTree →
    treeWeight w T ≤ treeWeight w T'

/-- Total weight of a walk. -/
def walkWeight {n : ℕ} {G : SimpleGraph (Fin n)} (w : Sym2 (Fin n) → ℝ) {u v : Fin n}
    (p : G.Walk u v) : ℝ :=
  (p.edges.map w).sum

/-- `G` has a cycle of negative total weight. -/
def HasNegativeCycle {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) : Prop :=
  ∃ (u : Fin n) (c : G.Walk u u), c.IsCycle ∧ walkWeight w c < 0

/-- The proposed test fires: some edge `uv` of `G` that is not in the tree `T` satisfies
`dist_T(u,v) + w(uv) < 0`. Here `dist_T(u,v)` is the weight of the (unique) path from `u` to
`v` in `T`. -/
def TestFires {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (T : SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n, G.Adj u v ∧ ¬ T.Adj u v ∧
    ∃ p : T.Walk u v, p.IsPath ∧ walkWeight w p + w s(u, v) < 0

/-- The question asks whether the MST test always reports correctly: for every connected
weighted graph and every MST of it, there is a negative cycle exactly when the test fires. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), G.Connected →
      ∀ T : SimpleGraph (Fin n), IsMST G w T → (HasNegativeCycle G w ↔ TestFires G w T) := by
  sorry

end OMA.S_mo_229156
