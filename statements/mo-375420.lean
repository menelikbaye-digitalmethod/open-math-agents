import Mathlib

/-!
# The exterior of a Euclidean ball and its compactification

Source: https://mathoverflow.net/questions/375420

The exterior after removing an open ball is homeomorphic to the closed
ball with its center removed, by inversion in the boundary sphere.
The exterior is noncompact. Adding one point at infinity yields a closed
ball, and the extended homeomorphism sends infinity to the center.
-/

namespace OMA.S_mo_375420

open Metric Set

abbrev Exterior {E : Type*} [MetricSpace E] (c : E) (r : ℝ) :=
  ((ball c r)ᶜ : Set E)

def center {E : Type*} [MetricSpace E] (c : E) (r : ℝ) (hr : 0 ≤ r) :
    closedBall c r :=
  ⟨c, by simpa using hr⟩

abbrev Punctured {E : Type*} [MetricSpace E] (c : E) (r : ℝ) (hr : 0 ≤ r) :=
  ({center c r hr}ᶜ : Set (closedBall c r))

theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [Nontrivial E] (c : E) (r : ℝ) (hr : 0 < r),
    ¬ CompactSpace (Exterior c r) ∧
    ∃ (h : Exterior c r ≃ₜ Punctured c r hr.le)
      (H : OnePoint (Exterior c r) ≃ₜ closedBall c r),
      (∀ x, (h x).val.val = EuclideanGeometry.inversion c r x.val) ∧
      H OnePoint.infty = center c r hr.le ∧
      ∀ x : Exterior c r, H (x : OnePoint (Exterior c r)) = (h x).val := by
  sorry

end OMA.S_mo_375420
