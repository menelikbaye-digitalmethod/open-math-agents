import Mathlib

/-!
# Orientable 5-cycle double cover conjecture (Archdeacon, Jaeger)

Source: https://arxiv.org/abs/2607.16356 (Section 9.3, Conjecture 21)
Credit: @tushargupta-hy

Graphs may have parallel edges and loops (the source: "We allow parallel
edges and loops in graphs"), so the statement uses Mathlib's multigraph
`Graph α β` on a finite vertex set and finite edge set.

* Bridgeless: no vertex set `S` has exactly one edge with one end in `S` and
  the other end outside `S` (an edge is a bridge iff it alone forms a cut).
* An orientable 5-cycle double cover is a list of at most five Eulerian
  subgraphs, each with a directed Eulerian orientation, using every edge
  exactly once in each direction. It is encoded by five edge classes `C i`
  (empty classes pad the list to length five), a tail and a head for each
  edge of each class, in-degree = out-degree in every class at every vertex,
  every edge in exactly two classes, and the two classes containing an edge
  traversing it in opposite directions.
-/

namespace OMA.S_orientable_five_cycle_double_cover

theorem main : ∀ (α β : Type*) (G : Graph α β),
    G.vertexSet.Finite → G.edgeSet.Finite →
    (∀ S : Set α,
      {e | e ∈ G.edgeSet ∧ ∃ x y, G.IsLink e x y ∧ x ∈ S ∧ y ∉ S}.ncard ≠ 1) →
    ∃ (C : Fin 5 → Set β) (tail head : Fin 5 → β → α),
      (∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ e ∈ C i, G.IsLink e (tail i e) (head i e)) ∧
      (∀ i, ∀ x : α,
        {e | e ∈ C i ∧ tail i e = x}.ncard = {e | e ∈ C i ∧ head i e = x}.ncard) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2) ∧
      (∀ e ∈ G.edgeSet, ∀ i j, i ≠ j → e ∈ C i → e ∈ C j →
        tail i e = head j e ∧ head i e = tail j e) := by
  sorry

end OMA.S_orientable_five_cycle_double_cover
