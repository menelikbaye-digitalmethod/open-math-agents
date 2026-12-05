import Mathlib

/-!
# Five-colorability of highly connected 1-planar graphs

Source: https://mathoverflow.net/questions/474314
Credit: @saphitv

The title asks about 7-vertex-connected graphs. The final question also asks about
minimum degree seven. We state the five-color upper bound under either hypothesis.
The source recalls the six-color theorem for 1-planar graphs, so a failure of the
five-color bound gives a 1-planar graph of chromatic number six.
-/

namespace OMA.S_mo_474314

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The image of a simple arc with the endpoints excluded. -/
def edgeInterior (arc : C(unitInterval, Plane)) : Set Plane :=
  arc '' {t | (t : ℝ) ∈ Set.Ioo 0 1}

/-- A drawing by simple arcs, with each edge meeting at most one other edge in
its interior and with at most one interior meeting point. Shared endpoints are
allowed, and an edge interior avoids all vertex positions. -/
def IsOnePlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (pos : V → Plane) (arc : G.edgeSet → C(unitInterval, Plane)),
    Function.Injective pos ∧
    (∀ e, Function.Injective (arc e)) ∧
    (∀ e, Sym2.map pos e.1 = s(arc e 0, arc e 1)) ∧
    (∀ e v, pos v ∉ edgeInterior (arc e)) ∧
    ∀ e, Set.Subsingleton {fp : G.edgeSet × Plane |
      fp.1 ≠ e ∧ fp.2 ∈ edgeInterior (arc e) ∩ edgeInterior (arc fp.1)}

/-- A graph is 7-vertex-connected when it has at least eight vertices and remains
connected after deleting any set of at most six vertices. -/
def SevenConnected {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  7 < Fintype.card V ∧
    ∀ s : Finset V, s.card < 7 → (G.induce {v | v ∉ s}).Connected

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsOnePlanar G → (SevenConnected G ∨ G.minDegree = 7) → G.Colorable 5 := by
  sorry

end OMA.S_mo_474314
