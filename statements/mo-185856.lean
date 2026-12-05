import Mathlib

/-!
# Optimal planar net for catching convex shapes

Source: https://mathoverflow.net/questions/185856 (Joseph O'Rourke, 31 October 2014)
Credit: @sobrien032

Question. “Is there a more efficient net than this hexagonal tiling?”

`main` states the affirmative answer.

Conventions:
* The plane is Euclidean `ℝ²` with Lebesgue area. An infinite plane graph has
  infinitely many vertices or edges. Its vertices are embedded injectively
  and its edges are continuous simple arcs whose interiors are disjoint
  from each other and from the vertices. The endpoints are allowed to
  coincide for a loop. Connectivity uses the simple graph of endpoint pairs.
  The degree counts incident ends, including both ends of a loop.
* The carrier is the union of the closed edge images. Every closed convex
  subset of area at least one must intersect the carrier. All positions are
  included because the quantifier ranges over the subsets of the plane.
* Length is one-dimensional Hausdorff measure, so each shared string is counted
  once. The length per unit area is read as the upper asymptotic density in
  expanding centered squares. A strictly better density means an eventual
  bound by some nonnegative constant strictly below the reference density.
* The reference is the regular hexagonal tiling with area one per hexagon.
  For side length `s`, the area per cell is `(3 * √3 / 2) * s²` and the
  shared string length per cell is `3 * s`. The area-one density is therefore
  `√(2 * √3)`, about 1.8612. The post gives a tentative estimate of about 1.61.
* The illustrations, filtering application, separate unit-segment problem,
  and request for references are context rather than mathematical claims to prove.
-/

open Set MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_185856

abbrev Plane := WithLp 2 (ℝ × ℝ)

/-- The centered square of side length twice the radius. -/
def window (r : ℝ) : Set Plane :=
  WithLp.ofLp ⁻¹' (Icc (-r) r ×ˢ Icc (-r) r)

/-- The abstract graph given by the unordered endpoints of the embedded edges. -/
def graphOfEnds {V E : Type} (src dst : E → V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (range fun e => s(src e, dst e))

/-- A connected infinite plane graph, with embedded edges parametrized on the unit interval. -/
structure PlaneNet where
  Vertex : Type
  Edge : Type
  src : Edge → Vertex
  dst : Edge → Vertex
  position : Vertex → Plane
  position_injective : Function.Injective position
  arc : Edge → ℝ → Plane
  arc_zero : ∀ e, arc e 0 = position (src e)
  arc_one : ∀ e, arc e 1 = position (dst e)
  arc_continuous : ∀ e, ContinuousOn (arc e) (Icc 0 1)
  arc_injective : ∀ e, InjOn (arc e) (Ico 0 1)
  arc_interiors_disjoint : Pairwise fun e f => Disjoint (arc e '' Ioo 0 1) (arc f '' Ioo 0 1)
  vertex_avoided : ∀ v e, position v ∉ arc e '' Ioo 0 1
  connected : (graphOfEnds src dst).Preconnected
  infinite : Infinite (Vertex ⊕ Edge)
  no_leaf : ∀ v, {q : Edge × Bool | (if q.2 then src q.1 else dst q.1) = v}.encard ≠ 1

/-- All points of string in the net, including the endpoints of its edges. -/
def PlaneNet.carrier (N : PlaneNet) : Set Plane :=
  ⋃ e, N.arc e '' Icc 0 1

/-- Catch every closed convex set of planar area at least one, in every placement. -/
def PlaneNet.catches (N : PlaneNet) : Prop :=
  ∀ C : Set Plane, IsClosed C → Convex ℝ C → 1 ≤ volume C → (C ∩ N.carrier).Nonempty

/-- A strict comparison for upper asymptotic string length per unit area. -/
def PlaneNet.betterThan (N : PlaneNet) (d : ℝ) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ b < d ∧ ∀ᶠ r : ℝ in Filter.atTop,
    μH[1] (N.carrier ∩ window r) ≤ ENNReal.ofReal b * volume (window r)

/-- There is a net that catches the required shapes using less string per unit area. -/
theorem main : ∃ N : PlaneNet, N.catches ∧ N.betterThan (Real.sqrt (2 * Real.sqrt 3)) := by
  sorry

end OMA.S_mo_185856
