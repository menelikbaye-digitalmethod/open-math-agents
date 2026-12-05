import Mathlib

/-!
# The greedy bound for the weighted chromatic number of a graph

Source: https://mathoverflow.net/questions/326936
Credit: @yhay81

For a finite simple graph `G` with a nonnegative integer weight `w` on its vertices, the
weighted chromatic number `χ(G, w)` is the least number of colors such that each vertex `v`
can be assigned a set of `w(v)` colors, with disjoint color sets on adjacent vertices. The
question states that generalizing the greedy coloring algorithm gives the bound
`χ(G, w) ≤ max_v (w(v) + w(N(v)))`, where `w(N(v))` is the total weight of the neighbors of
`v`, and then asks for an analogous bound for hypergraphs.

The graph bound is stated here, in the form: with `M = max_v (w(v) + w(N(v)))` there is an
assignment of color sets `c v ⊆ {0, …, M - 1}` with `|c v| = w(v)` and `c u`, `c v` disjoint
whenever `u` and `v` are adjacent.

Not stated here: the hypergraph question.
-/

namespace OMA.S_mo_326936

/-- A weighted coloring with `max_v (w(v) + w(N(v)))` colors exists. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (w : V → ℕ),
      ∃ c : V → Finset ℕ,
        (∀ v, (c v).card = w v) ∧
        (∀ u v, G.Adj u v → Disjoint (c u) (c v)) ∧
        (∀ v, c v ⊆ Finset.range
          (Finset.univ.sup fun x => w x + ∑ u ∈ G.neighborFinset x, w u)) := by
  sorry

end OMA.S_mo_326936
