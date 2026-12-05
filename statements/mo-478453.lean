import Mathlib

/-!
# Test probability distributions increasing in convex order on ℝ²?

Source: https://mathoverflow.net/questions/478453

With finite first moments, it suffices to test the integrals of finite
maxima of affine functions on the plane.
-/

namespace OMA.S_mo_478453

open MeasureTheory Set

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def LinearGrowth (f : Plane → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C * (1 + ‖x‖)

def affineMax (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) : ℕ → Plane → ℝ
  | 0 => fun x => l 0 x + c 0
  | n + 1 => fun x => max (affineMax l c n x) (l (n + 1) x + c (n + 1))

theorem main :
    ∀ (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Integrable (fun x : Plane => ‖x‖) μ →
      Integrable (fun x : Plane => ‖x‖) ν →
      ((∀ f : Plane → ℝ, ConvexOn ℝ univ f → LinearGrowth f →
          (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) ↔
        ∀ (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (n : ℕ),
          (∫ x, affineMax l c n x ∂μ) ≤ ∫ x, affineMax l c n x ∂ν) := by
  sorry

end OMA.S_mo_478453
