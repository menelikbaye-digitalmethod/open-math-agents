import Mathlib

/-!
# Isomorphism of directed graphs and their barycentric subdivisions

Source: https://mathoverflow.net/questions/295340
Credit: Ethan Splaver

The second assertion in the question asks whether isomorphism of directed graphs is
equivalent to isomorphism of their barycentric subdivisions. The author's update
states this for all finite directed graphs.

Formalization notes
* A finite directed graph is a Mathlib `Digraph` on a finite vertex type. Its arcs
  are ordered pairs satisfying the adjacency relation, as in the source.
* The subdivision has a disjoint copy of the original vertices and one new vertex
  per arc. An arc from `v` to `w` becomes the two arcs from `v` to its new vertex
  and from its new vertex to `w`.
* A graph isomorphism is a `RelIso` of the two directed adjacency relations.
  The result concerns existence of an isomorphism in each direction of the equivalence.
-/

namespace OMA.S_mo_295340

/-- The ordered adjacent pairs of a directed graph. -/
def Arc {V : Type*} (G : Digraph V) := {p : V × V // G.Adj p.1 p.2}

/-- Barycentric subdivision, with each directed arc replaced by two directed arcs. -/
def subdivide {V : Type*} (G : Digraph V) : Digraph (V ⊕ Arc G) where
  Adj
    | .inl v, .inr a => v = a.val.1
    | .inr a, .inl v => a.val.2 = v
    | _, _ => False

theorem main : ∀ (V W : Type*) [Finite V] [Finite W] (G : Digraph V) (H : Digraph W),
    Nonempty (G.Adj ≃r H.Adj) ↔ Nonempty ((subdivide G).Adj ≃r (subdivide H).Adj) := by
  sorry

end OMA.S_mo_295340
