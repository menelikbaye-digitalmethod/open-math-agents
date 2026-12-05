import Mathlib

/-!
# Mean monochromatic cluster size

Wolfgang's MathOverflow question 407222 asks for cell counts on square, triangular,
hexagonal and Penrose kite-and-dart tilings, and asks about dependence on mean
corner valence. Source: https://mathoverflow.net/questions/407222
Formalized for @tomkimberlin.

Draw the colors independently and uniformly. Given the coloring, sample either
a cluster uniformly or a cell uniformly. Finite patches have free boundaries.
On the infinite plane a specified tile has a cluster under the full product
color law. For a spatially typical cell or cluster we use increasing square
windows and extended nonnegative limits wherever they exist. This specifies how
to weight inequivalent cells in an aperiodic tiling.

The finite answer uses inclusion-exclusion, as in project note 870112. For each
of the four named families the target asks for convergence to the explicit
edge-sum value. Wolfgang poses corner universality as a question. The final
conjuncts express the proposed negative answer for each sampling law, suggested
by the square/rhombille comparisons in notes 649653 and 868032.
-/

namespace OMA.S_mo_407222

open Filter Set MeasureTheory
open scoped BigOperators Classical ENNReal Topology

inductive Sampling where
  | cluster
  | cell

/-- The spanning graph of edge-adjacent cells of the same color. -/
def monoGraph {V : Type} {k : ℕ} (G : SimpleGraph V) (c : V → Fin k) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ c v = c w
  symm.symm v w h := ⟨G.symm.symm v w h.1, h.2.symm⟩
  loopless.irrefl v h := G.loopless.irrefl v h.1

noncomputable def cellsInCluster {V : Type} [Fintype V] (H : SimpleGraph V) (v : V) : ℚ :=
  (H.connectedComponentMk v).supp.ncard

/-- Given a single coloring's cluster graph, draw one cluster or one cell. -/
noncomputable def meanInGraph {V : Type} [Fintype V] (s : Sampling) (H : SimpleGraph V) : ℚ :=
  match s with
  | .cluster => (Fintype.card V : ℚ) / Nat.card H.ConnectedComponent
  | .cell => (∑ v : V, cellsInCluster H v) / Fintype.card V

/-- Each labeled coloring has probability `1 / k ^ |V|`. -/
noncomputable def meanOverColors {V : Type} [Fintype V]
    (s : Sampling) (G : SimpleGraph V) (k : ℕ) : ℚ :=
  (∑ c : V → Fin k, meanInGraph s (monoGraph G c)) / (k : ℚ) ^ Fintype.card V

/-- Count colorings with monochromatic edge set exactly `A`. Requiring agreement
on every edge of `B` leaves one free color per spanning component of `B`. -/
noncomputable def exactEdgeCount {V : Type} [Fintype V]
    (E A : Finset (Sym2 V)) (k : ℕ) : ℤ :=
  ∑ B ∈ E.powerset, if A ⊆ B then
    (-1 : ℤ) ^ (B.card - A.card) *
      (k : ℤ) ^ Nat.card (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).ConnectedComponent
    else 0

noncomputable def edgeAverage {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (statistic : SimpleGraph V → ℚ) : ℚ :=
  let E := G.edgeSet.toFinite.toFinset
  (∑ A ∈ E.powerset, (exactEdgeCount E A k : ℚ) *
    statistic (SimpleGraph.fromEdgeSet (A : Set (Sym2 V)))) / (k : ℚ) ^ Fintype.card V

abbrev Plane := ℝ × ℝ

def windowBox (r : ℕ) : Set Plane := Icc (-(r : ℝ), -(r : ℝ)) ((r : ℝ), (r : ℝ))

/-- A polygonal closed disk, allowing concave tiles such as a Penrose dart.
Consecutive straight-through points cannot increase the number of corners. -/
structure Tile where
  sideCount : ℕ
  atLeastThree : 3 ≤ sideCount
  polygon : Polygon Plane sideCount
  distinctCorners : Function.Injective polygon.vertices
  genuineCorners : ∀ i, ¬ Collinear ℝ
    ({polygon i, polygon (finRotate sideCount i),
      polygon (finRotate sideCount (finRotate sideCount i))} : Set Plane)
  region : Set Plane
  closedDisk : Nonempty (region ≃ₜ ↥(windowBox 1))
  regularRegion : closure (interior region) = region
  boundaryEq : frontier region = polygon.boundary ℝ

/-- The tile index counts each tile once, including tiles of unequal area. -/
structure PlaneTiling where
  Cell : Type
  tile : Cell → Tile
  disjointInteriors : Pairwise fun i j => Disjoint (interior (tile i).region) (interior (tile j).region)
  covers : (⋃ i, (tile i).region) = univ
  finiteWindows : ∀ r : ℕ, {i | ((tile i).region ∩ windowBox r).Nonempty}.Finite

/-- Distinct tiles are adjacent when they share a segment of positive length. -/
def PlaneTiling.dual (T : PlaneTiling) : SimpleGraph T.Cell where
  Adj i j := i ≠ j ∧ ∃ a b : Plane, a ≠ b ∧
    segment ℝ a b ⊆ (T.tile i).region ∩ (T.tile j).region
  symm.symm i j h := by
    obtain ⟨hne, a, b, hab, hsub⟩ := h
    exact ⟨hne.symm, a, b, hab, by simpa only [inter_comm] using hsub⟩
  loopless.irrefl i h := h.1 rfl

noncomputable def PlaneTiling.window (T : PlaneTiling) (r : ℕ) : Finset T.Cell :=
  (T.finiteWindows r).toFinset

def PlaneTiling.onCells (T : PlaneTiling) (cells : Finset T.Cell) : SimpleGraph ↥cells :=
  T.dual.comap Subtype.val

noncomputable def PlaneTiling.patch (T : PlaneTiling) (r : ℕ) : SimpleGraph ↥(T.window r) :=
  T.onCells (T.window r)

/-- Each complete tile side is also a complete side of the tile across it. -/
def PlaneTiling.edgeToEdge (T : PlaneTiling) : Prop :=
  ∀ (i : T.Cell) (a : Fin (T.tile i).sideCount),
    ∃ (j : T.Cell) (b : Fin (T.tile j).sideCount), j ≠ i ∧
      (T.tile i).polygon.edgeSet ℝ a = (T.tile j).polygon.edgeSet ℝ b

/-- The usual tiling by congruent regular n-gons. Complex coordinates give
Euclidean circles even though the window boxes use Cartesian coordinates. -/
def PlaneTiling.regularGrid (T : PlaneTiling) (n : ℕ) : Prop :=
  T.edgeToEdge ∧ ∃ radius : ℝ, 0 < radius ∧ ∀ i, ∃ center scale : ℂ,
    ‖scale‖ = radius ∧ Set.range (fun j => Complex.mk ((T.tile i).polygon j).1
      ((T.tile i).polygon j).2) =
      (fun z : ℂ => center + scale * z) '' {z : ℂ | z ^ n = 1}

/-- Squared Euclidean distance in Cartesian coordinates. -/
def planeDistSq (p q : Plane) : ℝ := (p.1 - q.1)^2 + (p.2 - q.2)^2

/-- Start at the vertex between the two long sides and follow the stored cyclic
order. The long-to-long tip and the short-to-short tip are a long diagonal
apart on the kite, a short diagonal apart on the dart. This fixes both
triangles on the symmetry axis by their three side lengths. The two axial
vertices carry one mark, inverted between a kite and a dart. -/
def IsMarkedPenroseTile (t : Tile) (short : ℝ) (mark : Plane → Bool) : Prop :=
  t.sideCount = 4 ∧ ∃ (start : Fin t.sideCount) (kite : Bool),
    let next := finRotate t.sideCount
    let a := t.polygon start
    let b := t.polygon (next start)
    let c := t.polygon (next (next start))
    let d := t.polygon (next (next (next start)))
    let long := Real.goldenRatio * short
    planeDistSq a b = long^2 ∧ planeDistSq b c = short^2 ∧
    planeDistSq c d = short^2 ∧ planeDistSq d a = long^2 ∧
    planeDistSq a c = (if kite then long else short)^2 ∧
    mark a = kite ∧ mark b = !kite ∧ mark c = kite ∧ mark d = !kite

/-- P2 kite-and-dart tilings, at any common scale and with either orientation.
One marking on geometric vertices enforces the matching rule across tiles.
See Fig. 3 in The Leaf Function of Penrose P2 Graphs
(https://dmtcs.episciences.org/articles/16463/download#page=5). -/
def IsPenroseP2 (T : PlaneTiling) : Prop :=
  T.edgeToEdge ∧ ∃ (short : ℝ) (mark : Plane → Bool), 0 < short ∧
    ∀ i : T.Cell, IsMarkedPenroseTile (T.tile i) short mark

/-- The four families requested in the original question. -/
def RequestedTiling (T : PlaneTiling) : Prop :=
  T.regularGrid 4 ∨ T.regularGrid 3 ∨ T.regularGrid 6 ∨ IsPenroseP2 T

/-- A fixed tile in the full infinite coloring. Summing indicators of reachability
gives infinite size to an infinite monochromatic cluster. -/
noncomputable def rootMean (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell) : ℝ≥0∞ :=
  let law : Measure (T.Cell → Fin k) :=
    Measure.infinitePi fun _ : T.Cell => (PMF.uniformOfFintype (Fin k)).toMeasure
  ∫⁻ c, (∑' w : T.Cell, if (monoGraph T.dual c).Reachable v w then (1 : ℝ≥0∞) else 0) ∂law

noncomputable def rootWindowSum (T : PlaneTiling) (k : ℕ) (v : T.Cell) (r : ℕ) : ℝ≥0∞ :=
  if h : v ∈ T.window r then ENNReal.ofReal
    (edgeAverage (T.patch r) k (fun H => cellsInCluster H ⟨v, h⟩) : ℝ)
  else 0

/-- Average over distinct geometric corners in the box. Every incident tile
is counted even if part of that tile lies outside the box. -/
noncomputable def PlaneTiling.cornerMean (T : PlaneTiling) (r : ℕ) : ℚ :=
  let cells := T.window r
  let corners := (cells.biUnion (fun i => Finset.univ.image (T.tile i).polygon.vertices)).filter
    (fun x => x ∈ windowBox r)
  (∑ x ∈ corners, (((cells.filter fun i => x ∈ (T.tile i).region).card : ℕ) : ℚ)) / corners.card

def HasMean (T : PlaneTiling) (s : Sampling) (k : ℕ) (m : ℝ≥0∞) : Prop :=
  Tendsto (fun r => ENNReal.ofReal (meanOverColors s (T.patch r) k : ℝ)) atTop (𝓝 m)

/-- An explicit extended value built from finite edge sets and component counts.
The named-tiling clause of main asks for convergence to this value. -/
noncomputable def spatialAnswer (T : PlaneTiling) (s : Sampling) (k : ℕ) : ℝ≥0∞ :=
  Filter.liminf (fun r : ℕ => ENNReal.ofReal (edgeAverage (T.patch r) k (meanInGraph s) : ℝ)) atTop

def HasCornerMean (T : PlaneTiling) (d : ℝ) : Prop :=
  Tendsto (fun r => (T.cornerMean r : ℝ)) atTop (𝓝 d)

/-- At each fixed positive number of colors, equal limiting primal corner
valences would force equal limiting cluster sizes for this sampling rule. -/
def DeterminedByCorners (s : Sampling) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (T U : PlaneTiling) (d : ℝ) (x y : ℝ≥0∞),
    HasCornerMean T d → HasCornerMean U d → HasMean T s k x → HasMean U s k y → x = y

/-- Exact finite sums, the infinite fixed-tile mean, spatial limiting means,
and the corner-valence question for each sampling convention. -/
theorem main :
    (∀ (T : PlaneTiling) (cells : Finset T.Cell), cells.Nonempty → ∀ k : ℕ, 0 < k →
      ∀ s : Sampling, meanOverColors s (T.onCells cells) k =
        edgeAverage (T.onCells cells) k (meanInGraph s)) ∧
    (∀ (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell),
      rootMean T k v = ⨆ r : ℕ, rootWindowSum T k v r) ∧
    (∀ T : PlaneTiling, RequestedTiling T → ∀ k : ℕ, 0 < k → ∀ s : Sampling,
      HasMean T s k (spatialAnswer T s k)) ∧
    ¬ DeterminedByCorners .cluster ∧ ¬ DeterminedByCorners .cell := by
  sorry

end OMA.S_mo_407222

