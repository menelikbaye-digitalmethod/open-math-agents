import Mathlib

/-!
# Crossing numbers and coloring

Source: https://www.openproblemgarden.org/op/crossing_numbers_and_coloring
Credit: @trnorga

Albertson's conjecture, exactly as the source states it: every graph `G` with
chromatic number at least `t` satisfies `cr G ≥ cr K_t`, where `cr` is the
crossing number (the least number of crossings over all drawings of the graph in
the plane) and `K_t` is the complete graph on `t` vertices.

The definitions below are the standard ones.

* A drawing of a graph consists of distinct points of the plane for the vertices,
  and for every edge a continuous arc joining its two endpoints.
* The drawing is in general position: the interior of an arc is simple (the arc
  does not self-intersect), it contains no vertex, the interiors of two distinct
  edges meet in at most one point, and no point lies in the interiors of three
  distinct edges at once.  These are the usual conditions on a drawing used to
  define the crossing number.
* A crossing point is a point lying in the interiors of two distinct edges; under
  the conditions above, crossing points correspond exactly to pairs of edges that
  cross, each crossing once.  The number of crossings of a drawing is the number
  of crossing points, and `cr G` is the least such number over all drawings.
* Graphs are finite, as is standard for crossing numbers (`Set.ncard` of an
  infinite set is not the number of crossing points, so finiteness is needed for
  the count to be the crossing count).  `cr` is `ℕ∞`-valued, as is Mathlib's
  chromatic number; it is finite for finite graphs, since every finite graph has
  a drawing (a straight-line drawing, perturbed into general position).
-/

namespace OMA.S_opg_crossing_numbers_and_coloring

open Set

variable {V : Type*}

/-- The unordered pairs `(u, v)` and `(u', v')` are the same undirected edge. -/
def SameEdge (u v u' v' : V) : Prop := (u = u' ∧ v = v') ∨ (u = v' ∧ v = u')

/-- The interior of the arc `f` on `[0, 1]`, i.e. the part of the edge away from
its two endpoints. -/
def arcInterior (f : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) := f '' Ioo (0 : ℝ) 1

/-- A drawing of a graph in the plane, in general position: vertices are distinct
points, every edge is a continuous arc between its endpoints, the interior of an
arc is simple and contains no vertex, the interiors of two distinct edges meet in
at most one point, and no point lies in the interiors of three distinct edges. -/
structure PlaneDrawing (G : SimpleGraph V) where
  /-- The point of the plane assigned to each vertex. -/
  pos : V → ℝ × ℝ
  /-- Distinct vertices are drawn at distinct points. -/
  pos_inj : Function.Injective pos
  /-- The arc drawn for the ordered pair of vertices `(u, v)`. -/
  arc : V → V → ℝ → ℝ × ℝ
  /-- The arc of an edge is continuous. -/
  arc_cont : ∀ ⦃u v : V⦄, G.Adj u v → ContinuousOn (arc u v) (Icc (0 : ℝ) 1)
  /-- The arc of an edge starts at one endpoint. -/
  arc_left : ∀ ⦃u v : V⦄, G.Adj u v → arc u v 0 = pos u
  /-- The arc of an edge ends at the other endpoint. -/
  arc_right : ∀ ⦃u v : V⦄, G.Adj u v → arc u v 1 = pos v
  /-- The interior of the arc of an edge is simple. -/
  arc_inj : ∀ ⦃u v : V⦄, G.Adj u v → InjOn (arc u v) (Ioo (0 : ℝ) 1)
  /-- The interior of the arc of an edge contains no vertex. -/
  arc_avoids : ∀ ⦃u v : V⦄, G.Adj u v →
    ∀ t ∈ Ioo (0 : ℝ) 1, arc u v t ∉ range pos
  /-- The interiors of two distinct edges meet in at most one point. -/
  pair_meet : ∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' →
    ¬ SameEdge u v u' v' → (arcInterior (arc u v) ∩ arcInterior (arc u' v')).ncard ≤ 1
  /-- No point lies in the interiors of three distinct edges at once. -/
  no_triple : ∀ ⦃u v u' v' u'' v'' : V⦄, G.Adj u v → G.Adj u' v' → G.Adj u'' v'' →
    ¬ SameEdge u v u' v' → ¬ SameEdge u v u'' v'' → ¬ SameEdge u' v' u'' v'' →
    (arcInterior (arc u v) ∩ arcInterior (arc u' v') ∩ arcInterior (arc u'' v'')).ncard = 0

/-- The crossing points of a drawing: the points lying in the interiors of two
distinct edges. -/
def crossingPoints (G : SimpleGraph V) (D : PlaneDrawing G) : Set (ℝ × ℝ) :=
  {p | ∃ u v u' v' : V, G.Adj u v ∧ G.Adj u' v' ∧ ¬ SameEdge u v u' v' ∧
    p ∈ arcInterior (D.arc u v) ∧ p ∈ arcInterior (D.arc u' v')}

/-- The number of crossings of a drawing. -/
noncomputable def numCrossings (G : SimpleGraph V) (D : PlaneDrawing G) : ℕ :=
  (crossingPoints G D).ncard

/-- The crossing number of a finite graph: the least number of crossings over all
drawings of the graph in the plane. -/
noncomputable def crossingNumber (G : SimpleGraph V) [Fintype V] : ℕ∞ :=
  ⨅ D : PlaneDrawing G, (numCrossings G D : ℕ∞)

theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
      (t : ℕ∞) ≤ G.chromaticNumber →
        crossingNumber (⊤ : SimpleGraph (Fin t)) ≤ crossingNumber G := by
  sorry

end OMA.S_opg_crossing_numbers_and_coloring
