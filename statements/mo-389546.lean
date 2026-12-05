import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
A sufficient condition for the restrictions of proper three-colorings to A and B
to be uncorrelated. An independent separator S may be recolored vertex by vertex
when each of its vertices has at most two neighbors.
Source: https://mathoverflow.net/questions/389546
-/

namespace OMA.S_mo_389546

theorem main :
    ∀ {V : Type} (G : SimpleGraph V) (A B L S : Set V),
      A ⊆ L \ S →
      B ⊆ Lᶜ \ S →
      (∀ ⦃v w⦄, G.Adj v w → v ∉ S → w ∉ S → (v ∈ L ↔ w ∈ L)) →
      (∀ ⦃v w⦄, G.Adj v w → v ∈ S → w ∉ S) →
      (∀ v ∈ S, ∃ a b : V, ∀ w, G.Adj v w → w = a ∨ w = b) →
      ∀ f g : G.Coloring (Fin 3),
        ∃ h : G.Coloring (Fin 3), Set.EqOn h f A ∧ Set.EqOn h g B :=
  by sorry

end OMA.S_mo_389546
