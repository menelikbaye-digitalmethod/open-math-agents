import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Quantified imbalance in signed graphs

Source: https://mathoverflow.net/questions/275093 (2017).
Credit: @yhay81

The question considers signings `s : E → {1, -1}` of a graph, extends the sign to paths as the
product of the edge signs, and calls a signed graph balanced if every closed path has sign `1`
(the asker later clarifies that closed walks, with repetitions allowed, are meant). As an example
of a nontrivial balanced signing it states: "a bipartite graph where all edges are labeled `-1`".

That example is stated here: for a graph `G` that is bipartite (`G.Colorable 2`) and the signing
with every edge labelled `-1`, every closed walk has sign `1`. A signing is given as a function
`s : V → V → ℤ` read on the edges, and `walkSign s w` is the product of `s u v` over the steps
`u → v` of the walk `w`.

Not stated here: the question about "horribly imbalanced" signings, where the closed walks of
each length split evenly between the two signs.
-/

namespace OMA.S_mo_275093

/-- The sign of a walk: the product of the signs of its steps. -/
def walkSign {V : Type} {G : SimpleGraph V} (s : V → V → ℤ) : {u v : V} → G.Walk u v → ℤ
  | _, _, .nil => 1
  | u, _, .cons (v := v) _ p => s u v * walkSign s p

/-- In a bipartite graph with all edges signed `-1`, every closed walk has sign `1`. -/
theorem main :
    ∀ (V : Type) (G : SimpleGraph V), G.Colorable 2 →
      ∀ (u : V) (w : G.Walk u u), walkSign (fun _ _ => -1) w = 1 := by
  sorry

end OMA.S_mo_275093
