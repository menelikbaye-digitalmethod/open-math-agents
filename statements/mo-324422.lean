import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# On Total Coloring of Regular Graphs

Source: https://mathoverflow.net/questions/324422
Credit: @journeyseeker29-dotcom

The question sketches an approach (start from a Brooks colouring of the vertices, then add
edges to the colour classes) to bound the total chromatic number of a regular graph, and asks
whether the resulting count of colour classes can be shown to stay within the bound of the
Total Colouring Conjecture (Behzad 1965, Vizing 1964): every simple graph of maximum degree
`Δ` has a total colouring with at most `Δ + 2` colours. The question restricts attention to
regular graphs, so that is the statement here: every finite `Δ`-regular simple graph has a
total colouring with `Δ + 2` colours.

A total colouring gives a colour to every vertex and every edge, such that adjacent vertices
get different colours, edges sharing an end vertex get different colours, and every edge gets
a colour different from both of its end vertices. Mathlib has no total colourings, so the
notion is defined below. Colours are `Fin (Δ + 2)`.
-/

namespace OMA.S_mo_324422

/-- A total colouring of `G` with colours in `α`: a colour for each vertex and for each edge
(edges given as `Sym2 V` with `e ∈ G.edgeSet`), proper on vertices, on edges, and between
each edge and its end vertices. -/
structure TotalColoring {V : Type*} (G : SimpleGraph V) (α : Type*) where
  vertexColor : V → α
  edgeColor : Sym2 V → α
  vertex_ne : ∀ u v, G.Adj u v → vertexColor u ≠ vertexColor v
  edge_ne : ∀ e f, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
    (∃ v, v ∈ e ∧ v ∈ f) → edgeColor e ≠ edgeColor f
  incident_ne : ∀ e, e ∈ G.edgeSet → ∀ v, v ∈ e → edgeColor e ≠ vertexColor v

/-- Total Colouring Conjecture for regular graphs: every finite `Δ`-regular simple graph has
a total colouring with `Δ + 2` colours. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      G.IsRegularOfDegree Δ → Nonempty (TotalColoring G (Fin (Δ + 2))) := by
  sorry

end OMA.S_mo_324422
