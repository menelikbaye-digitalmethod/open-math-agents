import Mathlib

/-!
# On possible generalizations of the Steiner ellipse

Source: https://mathoverflow.net/questions/408288
Credit: @gabrielmontufar

This formalizes the first question for the containing region. Given a convex
quadrilateral, is there a largest-area containing convex region in which that
quadrilateral is area-maximizing, and can such a region be a filled 3-ellipse?
The competing regions are compact and convex. A filled 3-ellipse is the
sublevel set of the sum of the distances to three distinct foci, following the
region bounded by the curve in https://arxiv.org/abs/math/0702005.
-/

namespace OMA.S_mo_408288

open Set MeasureTheory
open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def IsConvexQuadrilateral (Q : Set Plane) : Prop :=
  ∃ vertices : Fin 4 → Plane, ConvexIndependent ℝ vertices ∧
    Q = convexHull ℝ (range vertices)

def IsAdmissibleRegion (Q C : Set Plane) : Prop :=
  IsCompact C ∧ Convex ℝ C ∧ Q ⊆ C ∧
    ∀ Q' : Set Plane, IsConvexQuadrilateral Q' → Q' ⊆ C → volume Q' ≤ volume Q

def IsFilledThreeEllipse (C : Set Plane) : Prop :=
  ∃ (foci : Fin 3 → Plane) (bound : ℝ), Function.Injective foci ∧ 0 < bound ∧
    C = {x | ∑ i, dist x (foci i) ≤ bound}

theorem main : ∀ Q : Set Plane, IsConvexQuadrilateral Q →
    ∃ C : Set Plane, IsAdmissibleRegion Q C ∧ IsFilledThreeEllipse C ∧
      ∀ D : Set Plane, IsAdmissibleRegion Q D → volume D ≤ volume C := by
  sorry

end OMA.S_mo_408288
