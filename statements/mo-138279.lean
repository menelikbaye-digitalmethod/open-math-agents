import Mathlib

/-! Source: https://mathoverflow.net/questions/138279 -/

namespace OMA.S_mo_138279

def WellPointed {Y : Type} [TopologicalSpace Y] (b : Y) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (f : Y → Z) (p : unitInterval → Z),
    Continuous f → Continuous p → p 0 = f b →
    ∃ F : unitInterval × Y → Z, Continuous F ∧
      (∀ y, F (0, y) = f y) ∧ ∀ t, F (t, b) = p t

/-- The compactification is well-pointed when it is homeomorphic to a
subset of a normed vector space that is star-convex about the image of
infinity. In particular, deleting a point from a compact convex set
gives examples whenever that point is non-isolated. -/
theorem main : ∀ (X E : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (e : OnePoint X ≃ₜ s),
    StarConvex ℝ (e OnePoint.infty).val s → WellPointed (OnePoint.infty : OnePoint X) := by sorry

end OMA.S_mo_138279
