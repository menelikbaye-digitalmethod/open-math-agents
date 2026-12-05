import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Combination

/-!
R. Nandakumar, "Tiling with triangles with same Steiner ellipses":
https://mathoverflow.net/questions/425944/tiling-with-triangles-with-same-steiner-ellipses

Ellipses are their boundary curves. A triangle is a closed triangular
region, not an ordered triple. Tiles meet along arbitrary subsets of
their boundaries; in particular, the tiling need not be edge-to-edge.
As in the preceding MathOverflow question, the tiling is locally finite.
In the two tiling questions, eligible triangles may be moved rigidly
into position. In the third question the ellipses have fixed locations.
-/

namespace OMA.S_mo_425944

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Region := Set Plane
abbrev Placement := Plane ≃ᵃ[ℝ] Plane

/-- Three unit vectors marking a centered equilateral triangle. -/
noncomputable def referenceVertices : Set Plane :=
  {WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ),
   WithLp.toLp 2 (![-(1/2), Real.sqrt 3 / 2] : Fin 2 → ℝ),
   WithLp.toLp 2 (![-(1/2), -(Real.sqrt 3 / 2)] : Fin 2 → ℝ)}

noncomputable def region (A : Placement) : Region :=
  A '' convexHull ℝ referenceVertices

def outer (A : Placement) : Region := A '' Metric.sphere (0 : Plane) 1

def inner (A : Placement) : Region := A '' Metric.sphere (0 : Plane) (1/2)

def Congruent (S T : Region) : Prop :=
  ∃ f : IsometryEquiv Plane Plane, f '' S = T

def Tiling (tiles : Set Region) : Prop :=
  (∀ x : Plane, ∃ T ∈ tiles, x ∈ T) ∧
  (∀ R : ℝ, {T ∈ tiles | (T ∩ Metric.closedBall (0 : Plane) R).Nonempty}.Finite) ∧
  (∀ S ∈ tiles, ∀ T ∈ tiles, S ≠ T → Disjoint (interior S) (interior T))

def PairwiseIncongruent (tiles : Set Region) : Prop :=
  ∀ S ∈ tiles, ∀ T ∈ tiles, S ≠ T → ¬ Congruent S T

def CompatibleTiles (ellipseOf : Placement → Region) (E : Region)
    (tiles : Set Region) : Prop :=
  ∀ T ∈ tiles, ∃ A : Placement, region A = T ∧ Congruent (ellipseOf A) E

def PrescribedTriangles (C E : Region) : Set Region :=
  {T | ∃ A : Placement, region A = T ∧ outer A = C ∧ inner A = E}

def ConcentricHalf (C E : Region) : Prop :=
  ∃ A : Placement, outer A = C ∧
    (fun x : Plane => A 0 + (1/2 : ℝ) • (x - A 0)) '' C = E

/-- The answer to both tiling questions is negative. Two prescribed ellipses
are compatible exactly when the outer one is nondegenerate and the inner one
is its concentric half-size copy. In that case there are infinitely many
located triangles, not merely infinitely many vertex orderings. -/
theorem main :
    (∀ E : Region, ¬ ∃ tiles : Set Region,
      Tiling tiles ∧ PairwiseIncongruent tiles ∧ CompatibleTiles outer E tiles) ∧
    (∀ E : Region, ¬ ∃ tiles : Set Region,
      Tiling tiles ∧ PairwiseIncongruent tiles ∧ CompatibleTiles inner E tiles) ∧
    (∀ C E : Region,
      ((PrescribedTriangles C E).Nonempty ↔ ConcentricHalf C E) ∧
      ((PrescribedTriangles C E).Infinite ↔ ConcentricHalf C E)) := by sorry

end OMA.S_mo_425944
