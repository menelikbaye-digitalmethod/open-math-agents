import Mathlib

/-!
# Sharp boundary parametrizations for symmetric convex curves

Source: https://mathoverflow.net/questions/134083
Credit: @strickvl

Translate the center to zero and rotate the two symmetry axes to the real
and imaginary axes. Central symmetry and conjugation then give both
reflections. The metric is Euclidean chord distance on both boundaries.
-/

namespace OMA.S_mo_134083

abbrev UnitCircle := ↥(Metric.sphere (0 : ℂ) 1)

noncomputable def innerRadius (K : Set ℂ) : ℝ :=
  sInf ((fun z : ℂ => ‖z‖) '' frontier K)

def symmetricBody (K : Set ℂ) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (0 : ℂ) ∈ interior K ∧
  (∀ z : ℂ, z ∈ K ↔ -z ∈ K) ∧ (∀ z : ℂ, z ∈ K ↔ star z ∈ K)

noncomputable def upper {K : Set ℂ} (f : UnitCircle ≃ₜ ↥(frontier K)) : Prop :=
  ∀ x y, dist (f x) (f y) ≤ (Metric.diam (frontier K) / 2) * dist x y

theorem main : ∀ K : Set ℂ, symmetricBody K →
    (∃ f : UnitCircle ≃ₜ ↥(frontier K), upper f ∧
      ∀ x y, innerRadius K * dist x y ≤ dist (f x) (f y)) ∧
    (∃ f : UnitCircle ≃ₜ ↥(frontier K), upper f) := by
  sorry

end OMA.S_mo_134083
