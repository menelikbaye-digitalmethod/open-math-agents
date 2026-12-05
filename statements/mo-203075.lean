import Mathlib

/-! Source: https://mathoverflow.net/questions/203075 -/

namespace OMA.S_mo_203075

open Set MeasureTheory
open scoped BigOperators

/-- A finite affine basis gives this bound from the norms of its barycentric
coordinate functionals. The radius is centered at the simplex centroid. -/
noncomputable def simplexRadius {d : ℕ} {ι : Type*} [Fintype ι]
    (b : AffineBasis ι ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ((Fintype.card ι : ℝ) * (1 + ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖))⁻¹

/-- An inscribed ball in a full-dimensional convex hull has an explicit radius from the affine coordinates of any full-dimensional simplex formed by points of the set. -/
theorem main : ∀ (d : ℕ) (V : Set (EuclideanSpace ℝ (Fin d))),
  0 < volume (convexHull ℝ V) →
    (∃ s : Set (EuclideanSpace ℝ (Fin d)), s ⊆ V ∧
      ∃ b : AffineBasis s ℝ (EuclideanSpace ℝ (Fin d)), ⇑b = Subtype.val) ∧
    ∀ {ι : Type} [Fintype ι] (b : AffineBasis ι ℝ (EuclideanSpace ℝ (Fin d))),
      range b ⊆ V → 0 < simplexRadius b ∧
        Metric.closedBall (Finset.univ.centroid ℝ b) (simplexRadius b) ⊆ convexHull ℝ V := by sorry

end OMA.S_mo_203075
