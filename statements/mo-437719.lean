import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Attainment of the least cut length in polygon equidissections

Source: https://mathoverflow.net/questions/437719. Polygons and pieces are
closed. Cut length measures the interior seams once, disregarding redundant
cuts and the old boundary. Rigid motions may include reflections.
Credit: @OriRune
-/

namespace OMA.S_mo_437719

open MeasureTheory
open scoped ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def PolygonalRegion (S : Set Plane) : Prop :=
  IsCompact S ∧ (interior S).Nonempty ∧ closure (interior S) = S ∧
    ∃ (n : ℕ) (u v : Fin n → Plane), frontier S = ⋃ i, segment ℝ (u i) (v i)

/-- A simple polygon is a polygonal region with the topology of the closed disk. -/
def Polygon (S : Set Plane) : Prop :=
  PolygonalRegion S ∧ Nonempty (S ≃ₜ Metric.closedBall (0 : Plane) 1)

structure Dissection (A B : Set Plane) where
  n : ℕ
  piece : Fin n → Set Plane
  move : Fin n → Plane ≃ᵢ Plane
  polygonal : ∀ i, PolygonalRegion (piece i)
  cover : (⋃ i, piece i) = A
  coverMoved : (⋃ i, move i '' piece i) = B
  disjointPieces : Pairwise (fun i j => Disjoint (interior (piece i)) (interior (piece j)))
  disjointMoved : Pairwise (fun i j =>
    Disjoint (interior (move i '' piece i)) (interior (move j '' piece j)))

noncomputable def cost {A B : Set Plane} (D : Dissection A B) : ℝ≥0∞ :=
  (Measure.hausdorffMeasure 1) ((⋃ i, frontier (D.piece i)) \ frontier A)

theorem main :
    ∀ (A B : Set Plane), Polygon A → Polygon B → volume A = volume B →
      ∃ D : Dissection A B, ∀ E : Dissection A B, cost D ≤ cost E := by
  sorry

end OMA.S_mo_437719
