import Mathlib

/-!
# 3-uniform tetrahedron-free hypergraph on seven vertices

Source: https://mathoverflow.net/questions/408150 (Thomas, 10 November 2021)
Credit: @sobrien032

Question. Is there a human proof that every 3-uniform hypergraph with 7 vertices and 24 edges contains a tetrahedron?

`main` states that every such hypergraph contains a tetrahedron.

Conventions:
* `H : Hypergraph (Fin 7)` uses all seven labels as its vertex set. Every seven-element vertex
  set can be labeled this way, and isolated vertices are allowed.
* Mathlib's `Hypergraph` has a set of distinct unordered edges. The hypotheses require exactly
  24 edges and exactly three vertices per edge, counted using `Set.encard`.
* A tetrahedron is a four-element vertex subset `Q` whose four three-element subsets are all
  edges of `H`.
* The request for a human proof describes the desired style of argument. The formal statement
  expresses the mathematical claim. The bounds at other sizes and the 23-edge construction are
  background.
-/

namespace OMA.S_mo_408150

theorem main : ∀ H : Hypergraph (Fin 7), H.vertexSet = Set.univ →
    H.edgeSet.encard = 24 → (∀ e ∈ H.edgeSet, e.encard = 3) →
    ∃ Q : Set (Fin 7), Q.encard = 4 ∧ Q ⊆ H.vertexSet ∧
      ∀ e ⊆ Q, e.encard = 3 → e ∈ H.edgeSet := by
  sorry

end OMA.S_mo_408150
