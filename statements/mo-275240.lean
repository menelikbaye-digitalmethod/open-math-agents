import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Imbalance in a signed graph

Source: https://mathoverflow.net/questions/275240.
Credit: @yhay81

A signing of a simple graph `G` is a function `s` from the edges to `{1, -1}`; the sign of a
path is the product of the signs of its edges, and the signed graph is balanced if every closed
path has sign `1` (a closed path is a closed walk: a sequence of adjacent edges starting and
ending at the same vertex, as the asker confirms in the comments). The question gives two
examples of balanced signings: the trivial signing with every edge labelled `1`, and a
bipartite graph with every edge labelled `-1`. These two claims are stated here, for an
arbitrary simple graph `G` (bipartite meaning `2`-colorable), with the sign of a closed walk
`p` computed as the product over the edge list `p.edges`.

Not stated here: the question itself, about "horribly imbalanced" signed graphs, where about half
of the closed walks of each length are balanced.
-/

namespace OMA.S_mo_275240

/-- The all-`1` signing of any graph is balanced, and the all-`(-1)` signing of a bipartite
graph is balanced. -/
theorem main : ∀ (V : Type) (G : SimpleGraph V),
    (∀ (v : V) (p : G.Walk v v), (p.edges.map (fun _ => (1 : ℤ))).prod = 1) ∧
    (G.Colorable 2 → ∀ (v : V) (p : G.Walk v v), (p.edges.map (fun _ => (-1 : ℤ))).prod = 1) := by
  sorry

end OMA.S_mo_275240
