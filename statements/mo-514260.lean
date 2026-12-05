import Mathlib

/-!
# The Kelly--Ulam reconstruction conjecture

Source: https://mathoverflow.net/questions/514260
Credit: @stoyanov-x

The source asks whether the proposed vertex-substitution argument proves the
Kelly--Ulam reconstruction conjecture.  The mathematical claim considered there
is: if finite simple graphs `G` and `H` on at least three vertices have the same
multiset of vertex-deleted subgraphs, then they are isomorphic.

The source spells out the equivalent hypomorphism formulation used below: there
is a bijection `f` between the vertex sets for which every card `G - v` is
isomorphic to the corresponding card `H - f v`.  A `Nonempty` graph isomorphism
is the conclusion that the argument aims to establish.
-/

namespace OMA.S_mo_514260

universe u

/-- The graph obtained by deleting one vertex and all incident edges. -/
def deleteVertex {V : Type u} (G : SimpleGraph V) (v : V) :
    SimpleGraph {w : V // w ≠ v} :=
  G.induce {w | w ≠ v}

/-- Graphs with equivalent multisets of vertex-deleted cards, using the
hypomorphism formulation stated in the source. -/
def Hypomorphic {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : V ≃ W, ∀ v : V, Nonempty (deleteVertex G v ≃g deleteVertex H (f v))

/-- Every finite simple graph on at least three vertices is determined up to
isomorphism by its multiset of vertex-deleted subgraphs. -/
theorem main :
    ∀ {V W : Type u} [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      3 ≤ Fintype.card V →
      Hypomorphic G H →
      Nonempty (G ≃g H) := by
  sorry

end OMA.S_mo_514260

