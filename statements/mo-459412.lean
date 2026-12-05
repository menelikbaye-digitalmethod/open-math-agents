import Mathlib

/-!
# What is the range of connectivity for maximal IC-planar graphs?

Source: https://mathoverflow.net/questions/459412
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

A graph is IC-planar if it has a drawing in the plane in which every edge is crossed at most once
and two pairs of crossing edges never share an end vertex (independent crossings). A graph is
maximal IC-planar if it is IC-planar and adding any edge destroys IC-planarity. The source notes
that 3-, 4- and 5-connected maximal IC-planar graphs exist and asks three questions: (1) are there
maximal IC-planar graphs with a cut vertex, (2) are there maximal IC-planar graphs of connectivity
2, and (3) are there 6-connected maximal IC-planar graphs?

`main` states question (3) in its affirmative form: some finite simple graph is maximal IC-planar
and 6-connected. Questions (1) and (2) are not stated here. The three are separate yes/no questions
and a statement file has a single `main`; joining them with `∧` or `∨` would let a proof or a
refutation settle one of them without saying which. So this file covers question (3) alone, and
(1) and (2) are left for separate statements.

Conventions.
* Graphs are finite simple graphs with vertex type `Fin n`.
* The plane is `EuclideanSpace ℝ (Fin 2)`. A drawing (`IsDrawing`) puts the vertices at distinct
  points and draws every edge `{u, v}` as a simple arc from the point of `u` to the point of `v`,
  that is, the image of `[0, 1]` under a continuous injective map (`IsArc`); no arc passes through
  the point of a vertex other than its two ends. These are the topological drawings of graph
  drawing, with no restriction on the shape of the arcs.
* A crossing (`IsCrossing`) of two different edges is a common point of their arcs that is not the
  point of a vertex. Arcs meet vertex points only at their ends, so a common end is not a crossing.
* An IC-planar drawing (`IsICDrawing`): every edge has at most one crossing (all crossing points on
  an edge are one point, shared with one other edge), and two different crossing pairs of edges
  have no end vertex in common.
* Usual variants of the definition give the same IC-planar graphs. Here a point where two arcs
  touch without crossing counts as a crossing, and crossings of adjacent edges are not excluded.
  Both can be removed by redrawing the arcs near that point without creating new crossings, so
  forbidding them would not change which graphs are IC-planar.
* Maximal (`IsMaximalICPlanar`): `G` is IC-planar and, for all distinct non-adjacent vertices `u`
  and `v`, the graph `G ⊔ edge u v` is not IC-planar (no IC-planar drawing at all, not just no
  extension of a fixed drawing). Edges are added between existing vertices. `SimpleGraph.edge u v`
  is Mathlib's graph whose only edge is `{u, v}` (`fromEdgeSet {s(u, v)}`).
* `k`-connected (`IsKConnected`), in the usual sense of connectivity at least `k`: more than `k`
  vertices, and deleting any set of fewer than `k` vertices leaves a connected graph. Mathlib has
  no vertex connectivity, so it is defined here.
-/

namespace OMA.S_mo_459412

/-- `A` is a simple arc from `p` to `q`: the image of `[0, 1]` under a continuous injective map
sending `0` to `p` and `1` to `q`. -/
def IsArc (A : Set (EuclideanSpace ℝ (Fin 2))) (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧
    γ 0 = p ∧ γ 1 = q ∧ γ '' Set.Icc 0 1 = A

variable {V : Type*}

/-- A drawing of `G`: vertex `v` at the point `pos v` (distinct vertices at distinct points), and
edge `e` drawn as the set `arc e`, a simple arc between the points of its two ends that contains
no other vertex point. -/
def IsDrawing (G : SimpleGraph V) (pos : V → EuclideanSpace ℝ (Fin 2))
    (arc : Sym2 V → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Function.Injective pos ∧
  (∀ u v : V, G.Adj u v → IsArc (arc s(u, v)) (pos u) (pos v)) ∧
  (∀ u v w : V, G.Adj u v → pos w ∈ arc s(u, v) → w = u ∨ w = v)

/-- `x` is a crossing of the edges `e` and `f`: they are different edges of `G`, and `x` is a
common point of their arcs that is not the point of a vertex. -/
def IsCrossing (G : SimpleGraph V) (pos : V → EuclideanSpace ℝ (Fin 2))
    (arc : Sym2 V → Set (EuclideanSpace ℝ (Fin 2))) (e f : Sym2 V)
    (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ e ≠ f ∧ x ∈ arc e ∧ x ∈ arc f ∧ x ∉ Set.range pos

/-- An IC-planar drawing: a drawing in which every edge has at most one crossing (at one point,
with one other edge), and two different crossing pairs of edges share no end vertex. -/
def IsICDrawing (G : SimpleGraph V) (pos : V → EuclideanSpace ℝ (Fin 2))
    (arc : Sym2 V → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsDrawing G pos arc ∧
  (∀ (e f g : Sym2 V) (x y : EuclideanSpace ℝ (Fin 2)),
    IsCrossing G pos arc e f x → IsCrossing G pos arc e g y → f = g ∧ x = y) ∧
  (∀ (e f e' f' : Sym2 V) (x y : EuclideanSpace ℝ (Fin 2)),
    IsCrossing G pos arc e f x → IsCrossing G pos arc e' f' y →
      (e = e' ∧ f = f') ∨ (e = f' ∧ f = e') ∨
      ∀ v : V, (v ∈ e ∨ v ∈ f) → ¬ (v ∈ e' ∨ v ∈ f'))

/-- `G` is IC-planar: it has an IC-planar drawing. -/
def IsICPlanar (G : SimpleGraph V) : Prop :=
  ∃ (pos : V → EuclideanSpace ℝ (Fin 2)) (arc : Sym2 V → Set (EuclideanSpace ℝ (Fin 2))),
    IsICDrawing G pos arc

/-- `G` is maximal IC-planar: it is IC-planar, and adding an edge between any two distinct
non-adjacent vertices gives a graph that is not IC-planar. -/
def IsMaximalICPlanar (G : SimpleGraph V) : Prop :=
  IsICPlanar G ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ IsICPlanar (G ⊔ SimpleGraph.edge u v)

/-- `G` is `k`-connected: it has more than `k` vertices, and deleting any set `X` of fewer than
`k` vertices leaves a connected graph (the subgraph induced on the remaining vertices). -/
def IsKConnected [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ X : Finset V, X.card < k → (G.induce ((X : Set V)ᶜ)).Connected

/-- Question (3) in affirmative form: some finite simple graph is maximal IC-planar and
6-connected. -/
theorem main : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), IsMaximalICPlanar G ∧ IsKConnected G 6 := by
  sorry

end OMA.S_mo_459412
