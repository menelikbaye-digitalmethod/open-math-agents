import Mathlib

/-! # Elliptic regularity theory in ℝ²
https://mathoverflow.net/questions/471211

Fixed-function exponential integrability from the normalized Moser–Trudinger estimate. The energy space is described by its norm, linear measurable representatives and bounded-function density (as supplied by smooth compactly supported approximation in H¹₀).
-/
namespace OMA.S_mo_471211
open MeasureTheory Set
abbrev Plane := EuclideanSpace ℝ (Fin 2)
theorem main : ∀ (D : Set Plane), IsOpen D → Bornology.IsBounded D →
  ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (f : H → Plane → ℝ),
  (∀ u, AEStronglyMeasurable (f u) (volume.restrict D)) →
  (∀ (a : ℝ) (u v : H), f (a • (u-v)) =ᵐ[volume.restrict D] fun x => a*(f u x-f v x)) →
  (∀ (u : H) (ε : ℝ), 0 < ε → ∃ (v : H) (B : ℝ), ‖u-v‖ < ε ∧ ∀ᵐ x ∂volume.restrict D, |f v x| ≤ B) →
  (∀ (w : H), ‖w‖ ≤ 1 → IntegrableOn (fun x => Real.exp (4*Real.pi*(f w x)^2)) D) →
  ∀ u (C : ℝ), 0 < C → IntegrableOn (fun x => Real.exp (C*(f u x)^2)) D := by sorry
end OMA.S_mo_471211
