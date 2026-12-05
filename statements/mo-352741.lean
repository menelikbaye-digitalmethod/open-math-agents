import Mathlib

/-!
# Deformations that flatten small curvature

Source: https://mathoverflow.net/questions/352741
Credit: @romechenko

We use the convex-polytope interpretation indicated by the requirement
of convex independence. The vertices form a finite set with none in
the convex hull of the others. Two vertices are neighbors if there is
a supporting functional whose only maximizing vertices are those two.

The angular defect of a convex vertex is the solid angle of its outward
normal cone. In three dimensions this is three times the volume of
that cone intersected with the unit ball.
-/

namespace OMA.S_mo_352741

open MeasureTheory
open scoped Classical

abbrev Point := EuclideanSpace ℝ (Fin 3)

noncomputable def angularDefect (V : Finset Point) (v : Point) : ℝ :=
  3 * (volume {a : Point | ‖a‖ ≤ 1 ∧ ∀ w ∈ V, inner ℝ a (w - v) ≤ 0}).toReal

def neighbors (V : Finset Point) (v : Point) : Set Point :=
  {u | u ∈ V ∧ u ≠ v ∧
    ∃ a : Point, a ≠ 0 ∧
      (∀ w ∈ V, inner ℝ a w ≤ inner ℝ a v) ∧
      ∀ w ∈ V, inner ℝ a w = inner ℝ a v ↔ w = v ∨ w = u}

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Finset Point), (interior (convexHull ℝ (V : Set Point))).Nonempty →
        (∀ v ∈ V, v ∉ convexHull ℝ (V.erase v : Set Point)) →
        ∀ v ∈ V, angularDefect V v ≤ δ →
          ∃ ρ : Point → Point,
            (∀ x y, dist x y ≤ (1 + ε) * dist (ρ x) (ρ y) ∧
              dist (ρ x) (ρ y) ≤ (1 + ε) * dist x y) ∧
            ρ v ∈ convexHull ℝ (ρ '' neighbors V v) := by
  sorry

end OMA.S_mo_352741
