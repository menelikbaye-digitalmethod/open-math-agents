import Mathlib

/-!
# A014543: Crossing counts in toroidal drawings of K_n exhibited by Guy, Jenkyns and Schaer (1968).

Source: https://oeis.org/A014543
Credit: @jsnider3

Formalizes the conjecture of Richard K. Guy, Tom Jenkyns, and Jonathan Schaer (1968) recorded in
OEIS A014543 (Eric W. Weisstein, Aug 29 2026):
`For 11 <= n <= 16, the exhibited drawings establish only cr_1(K_n) <= a(n); Guy, Jenkyns and
Schaer conjectured equality for n=11.`

With offset 1, the 11th term of A014543 is `a(11) = 42` (data: 0, 0, 0, 0, 0, 0, 0, 4, 9, 23, 42,
70, 105, 154, 226, 326), so the conjecture is `cr_1(K_11) = 42`, where `cr_1(K_n)` is the toroidal
crossing number of the complete graph `K_n`.

Conventions:
* The 2-torus is modeled as `Torus := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)` with its product
  quotient topology (homeomorphic to `S^1 × S^1`).
* The complete graph `K_n` has vertex set `Fin n` and unordered edges represented by ordered pairs
  `{pair : Fin n × Fin n // pair.1 < pair.2}`.
* Drawing definitions are adapted from the planar crossing-number formalization in
  `statements/arxiv-2009.03418.lean` (adapted from `openai/math`, Apache-2.0) to the 2-torus:
  a `ContinuousDrawing` assigns distinct points of `Torus` to vertices and injective `Path`s to
  edges whose open interiors `Set.Ioo (0 : unitInterval) 1` avoid all vertices.
* An `AdmissibleDrawing` requires finitely many interior crossing points, no triple intersections
  of edge interiors, and that every intersection between two distinct edge interiors is a
  `ProperCrossing`, witnessed by a local chart `OpenPartialHomeomorph Torus (ℝ × ℝ)` mapping the
  crossing point to `(0, 0)` and the two edge interiors onto the coordinate axes.
* `toroidalCrossingNumber G` is `sInf` of `crossingCount` over all admissible drawings of `G` on
  `Torus` (which is always nonempty since any finite graph admits a general-position straight-line
  drawing inside a small coordinate chart of the torus).
-/

namespace OMA.S_oeis_a014543

/-- The two-dimensional torus `ℝ/ℤ × ℝ/ℤ`. -/
abbrev Torus := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- A simple loopless graph given by vertex and edge types with endpoint maps. -/
structure Graph (Vertex Edge : Type) where
  src : Edge → Vertex
  dst : Edge → Vertex
  loopless : ∀ edge, src edge ≠ dst edge
  simple : ∀ edge other, ((src edge = src other ∧ dst edge = dst other) ∨
    (src edge = dst other ∧ dst edge = src other)) → edge = other

/-- Edges of the complete graph `K_n`, indexed by pairs `(u, v)` with `u < v`. -/
abbrev CompleteEdge (order : ℕ) := {pair : Fin order × Fin order // pair.1 < pair.2}

/-- The complete graph `K_n` on `Fin n`. -/
def completeGraph (order : ℕ) : Graph (Fin order) (CompleteEdge order) where
  src edge := edge.val.1
  dst edge := edge.val.2
  loopless edge := ne_of_lt edge.property
  simple edge other same := by
    rcases same with same | reversed
    · exact Subtype.ext (Prod.ext same.1 same.2)
    · have increasing := edge.property
      have other_increasing := other.property
      rw [reversed.1, reversed.2] at increasing
      exact (lt_asymm increasing other_increasing).elim

/-- A continuous drawing of a graph on the 2-torus: distinct vertices and simple edge arcs whose
open interiors avoid all vertices. -/
structure ContinuousDrawing {Vertex Edge : Type} (graph : Graph Vertex Edge) where
  vertex : Vertex → Torus
  vertex_injective : Function.Injective vertex
  edge : ∀ edge : Edge, Path (vertex (graph.src edge)) (vertex (graph.dst edge))
  edge_injective : ∀ selected, Function.Injective (edge selected)
  interior_avoids_vertices : ∀ selected time, time ∈ Set.Ioo (0 : unitInterval) 1 →
    ∀ other, edge selected time ≠ vertex other

/-- The open interior of an edge arc in a continuous toroidal drawing. -/
def edgeInterior {Vertex Edge : Type} {graph : Graph Vertex Edge}
    (drawing : ContinuousDrawing graph) (edge : Edge) : Set Torus :=
  drawing.edge edge '' Set.Ioo (0 : unitInterval) 1

/-- Two sets in `Torus` cross properly at `point` if a local chart to `ℝ × ℝ` sends `point` to
`(0, 0)` and the two sets to the coordinate axes. -/
structure ProperCrossing (first second : Set Torus) (point : Torus) : Prop where
  chart_exists : ∃ chart : OpenPartialHomeomorph Torus (ℝ × ℝ),
    point ∈ chart.source ∧ chart point = (0, 0) ∧
    chart '' (chart.source ∩ first) = chart.target ∩ {image | image.2 = 0} ∧
    chart '' (chart.source ∩ second) = chart.target ∩ {image | image.1 = 0}

/-- The set of crossing points where two distinct edge interiors meet. -/
def crossingPoints {Vertex Edge : Type} {graph : Graph Vertex Edge}
    (drawing : ContinuousDrawing graph) : Set Torus :=
  {point | ∃ edge other : Edge, edge ≠ other ∧
    point ∈ edgeInterior drawing edge ∧ point ∈ edgeInterior drawing other}

/-- An admissible drawing on the 2-torus has finitely many crossings, all proper, and no triple
intersections of edge interiors. -/
structure AdmissibleDrawing {Vertex Edge : Type} (graph : Graph Vertex Edge)
    extends ContinuousDrawing graph where
  crossings_finite : (crossingPoints toContinuousDrawing).Finite
  crossings_proper : ∀ edge other, edge ≠ other → ∀ point,
    point ∈ edgeInterior toContinuousDrawing edge →
    point ∈ edgeInterior toContinuousDrawing other →
    ProperCrossing (edgeInterior toContinuousDrawing edge)
      (edgeInterior toContinuousDrawing other) point
  no_triples : ∀ first second third, first ≠ second → first ≠ third → second ≠ third →
    edgeInterior toContinuousDrawing first ∩ edgeInterior toContinuousDrawing second ∩
      edgeInterior toContinuousDrawing third = ∅

/-- The number of crossing points of an admissible toroidal drawing. -/
noncomputable def crossingCount {Vertex Edge : Type} {graph : Graph Vertex Edge}
    (drawing : AdmissibleDrawing graph) : ℕ :=
  drawing.crossings_finite.toFinset.card

/-- The toroidal crossing number `cr_1(G)`: the minimum crossing count over all admissible
drawings of `G` on the 2-torus. -/
noncomputable def toroidalCrossingNumber {Vertex Edge : Type} (graph : Graph Vertex Edge) : ℕ :=
  sInf (Set.range (@crossingCount Vertex Edge graph))

/-- The conjecture of Guy, Jenkyns, and Schaer (1968) recorded in A014543:
the toroidal crossing number of `K_11` is 42. -/
theorem main : toroidalCrossingNumber (completeGraph 11) = 42 := by
  sorry

end OMA.S_oeis_a014543
