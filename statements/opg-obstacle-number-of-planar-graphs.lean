import Mathlib

/-!
# Obstacle number of planar graphs

Source: https://www.openproblemgarden.org/op/obstacle_number_of_planar_graphs
Credit: @trnorga

The source (Alpert, Koch, Laison, Obstacle numbers of graphs, Discrete Comput. Geom. 44 (2010)
223-244) defines: a `k`-obstacle drawing of a graph `G` is a mapping of the vertices of `G` to
points in the plane together with `k` polygonal obstacles, such that two vertices are adjacent
precisely if the line segment joining their two points does not intersect any obstacle. The
obstacle number of `G` is the least `k` for which `G` has a `k`-obstacle drawing. The source then
asks two questions:

1. Does there exist a planar graph with obstacle number greater than 1?
2. Is there some `k` such that every planar graph has obstacle number at most `k`?

Question 1 has since been answered yes: the icosahedron is planar and has obstacle number 2
(Berman, Chappell, Faudree, Gimbel, Hartman, Williams, Graphs with obstacle number greater than
one, J. Graph Algorithms Appl. 21 (2017), no. 6, 1107-1119). Question 2 is open; `main` states its
affirmative answer, that a single constant `k` bounds the obstacle number of every finite planar
graph.

Conventions, and the reading of the source:
* Graphs are finite simple graphs, given as a `SimpleGraph` on a finite vertex type `V`.
* `IsPlanar` is the plane-drawing definition already used on this desk for other planar-graph
  problems (`statements/opg-circular-chromatic-number-of-triangle-free-planar-graphs.lean`,
  copied verbatim): vertices at distinct points, edges drawn as arcs between their endpoints,
  and arcs meeting only at a shared endpoint.
* `IsPolygon` reads a polygon as the region it bounds: nonempty, compact, connected, with
  connected complement (so no holes), and with boundary covered by finitely many line segments.
  These are the simple polygons of the source, in the form used by later work on this invariant
  (Balko, Chaplick, Ganian, Gupta, Hoffmann, Valtr, Wolff, Bounding and computing obstacle
  numbers of graphs, SIAM J. Discrete Math. 38 (2024): pairwise disjoint simply connected closed
  polygonal regions). A single segment is allowed, its complement being connected; the source
  allows segment obstacles as a special case. Obstacles are pairwise disjoint.
* As in the source, the vertex points are in general position, no three collinear; collinearity
  is tested by the vanishing of the cross product of two difference vectors. The source assumes
  general position jointly for the vertex points and the polygon vertices; here the obstacles are
  regions rather than vertex lists, so the assumption is imposed on the vertex points, which is
  the same condition on those points.
* A `k`-obstacle drawing may use fewer than `k` obstacles: each of the `k` slots is either empty
  or a polygon. This makes `ObstacleDrawing G k` mean that the obstacle number of `G` is at most
  `k`, as in the source's question.
* The source asks a yes/no question; `main` states the answer yes, and a disproof answers no.
-/

namespace OMA.S_opg_obstacle_number_of_planar_graphs

open SimpleGraph

/-- Points of the plane. -/
abbrev Point : Type := ℝ × ℝ

/-- `G` has a plane drawing: vertices at distinct points, edges as arcs joining their endpoints,
with arc interiors avoiding all vertices and the interiors of all other arcs. -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (pos : V → ℝ × ℝ) (arc : G.edgeSet → C(unitInterval, ℝ × ℝ)),
    Function.Injective pos ∧
    (∀ e, Function.Injective (arc e)) ∧
    (∀ e, Sym2.map pos e.1 = s(arc e 0, arc e 1)) ∧
    (∀ e (t : unitInterval), (t : ℝ) ∈ Set.Ioo 0 1 → ∀ v, arc e t ≠ pos v) ∧
    (∀ e f, e ≠ f → ∀ s t : unitInterval, (s : ℝ) ∈ Set.Ioo 0 1 → (t : ℝ) ∈ Set.Ioo 0 1 →
      arc e s ≠ arc f t)

/-- The three points `a`, `b`, `c` are collinear. -/
def Collinear3 (a b c : Point) : Prop :=
  (b.1 - a.1) * (c.2 - a.2) = (b.2 - a.2) * (c.1 - a.1)

/-- A simple polygon of the plane, as the region it bounds: nonempty, compact, connected, with
connected complement, and with boundary covered by finitely many line segments. -/
def IsPolygon (P : Set Point) : Prop :=
  IsCompact P ∧ IsConnected P ∧ IsConnected Pᶜ ∧
    ∃ S : Finset (Point × Point),
      (∀ p ∈ S, p.1 ≠ p.2) ∧
      ∀ q : Point, q ∈ frontier P ↔ ∃ p ∈ S, q ∈ segment ℝ p.1 p.2

/-- `G` has a drawing with at most `k` polygonal obstacles: the vertices are placed at distinct
points in general position, each of the `k` slots is empty or a simple polygon, obstacles are
pairwise disjoint, and two vertices are adjacent exactly when the segment between them misses
every obstacle. -/
def ObstacleDrawing {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (f : V → Point) (O : Fin k → Set Point),
    Function.Injective f ∧
    (∀ a b c : V, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear3 (f a) (f b) (f c)) ∧
    (∀ i, O i = ∅ ∨ IsPolygon (O i)) ∧
    (∀ i j, i ≠ j → Disjoint (O i) (O j)) ∧
    ∀ a b : V, a ≠ b → (G.Adj a b ↔ ∀ i, Disjoint (segment ℝ (f a) (f b)) (O i))

/-- There is a single constant `k` such that every finite planar graph has obstacle number at
most `k`. -/
theorem main :
    ∃ k : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      IsPlanar G → ObstacleDrawing G k := by
  sorry

end OMA.S_opg_obstacle_number_of_planar_graphs
