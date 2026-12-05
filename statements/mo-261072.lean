import Mathlib

/-!
# Bipartite Defect in Graphs

Source: https://mathoverflow.net/questions/261072
Credit: @faddat

The question: Given a bipartition `V = B ∪ C` of the vertices of a graph, call an edge
`B`-monochromatic (or `C`-monochromatic) if both ends are in `B` (or in `C`) and monochromatic if
either holds. [...] Let `j` be the total number of odd cycles. [...] The linked question is

  Q1: If we insist on no `B`-monochromatic edges can we get a bipartition with no more than `j`
  `C`-monochromatic edges?

With this formulation it might be more natural to ask

  Q2: Can we get a bipartition with no more than `j` monochromatic edges?

We formalize Q2, the question this post itself poses (Q1 is the linked question): every finite
simple graph has a bipartition of its vertex set with at most `j` monochromatic edges. The answer
is yes.

Interpretation choices.
* Graphs are finite simple graphs (`SimpleGraph V` with `V` a finite type).
* A bipartition `V = B ∪ C` is given by a set `B` of vertices, with `C` its complement (a part
  is allowed to be empty). `mono G B` is the set of monochromatic edges: the edges `{a, b}` of
  `G` with `a ∈ B ↔ b ∈ B`.
* `j` is the total number of odd cycles of `G`. A cycle is counted as a subgraph, not as a
  closed walk with a base point and a direction: `oddCycles G` is the set of edge sets of the
  closed walks that are cycles (Mathlib's `Walk.IsCycle`: nontrivial closed trail with no
  repeated vertex except the base point) of odd length, and `j = (oddCycles G).ncard`.
-/

namespace OMA.S_mo_261072

/-- The odd cycles of `G`, each recorded by its set of edges. -/
def oddCycles {V : Type} (G : SimpleGraph V) : Set (Set (Sym2 V)) :=
  {S | ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ Odd p.length ∧ S = {e | e ∈ p.edges}}

/-- The monochromatic edges of `G` for the bipartition `V = B ∪ Bᶜ`: the edges with both ends in
`B` or both ends in the complement of `B`. -/
def mono {V : Type} (G : SimpleGraph V) (B : Set V) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ ∃ a b : V, e = s(a, b) ∧ (a ∈ B ↔ b ∈ B)}

/-- Q2: every finite graph has a bipartition with no more than `j` monochromatic edges, where `j`
is the total number of odd cycles. -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∃ B : Set V, (mono G B).ncard ≤ (oddCycles G).ncard := by
  sorry

end OMA.S_mo_261072
