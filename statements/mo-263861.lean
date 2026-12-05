import Mathlib

/-! Source: https://mathoverflow.net/questions/263861 -/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_263861

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def pathLength : (k : ℕ) → Plane → Plane → (Fin k → Plane) → ℝ
  | 0, p, q, _ => dist p q
  | k + 1, p, q, xs => dist p (xs 0) + pathLength k (xs 0) q (fun j => xs j.succ)

noncomputable def hopVolume (k : ℕ) (p q : Plane) (L : ℝ) : ℝ≥0∞ :=
  volume {xs : Fin k → Plane | pathLength k p q xs ≤ L}

/-- Slice a (k+1)-hop ellipse by its first waypoint. This computes each
volume by planar quadrature of the preceding volume, starting from the
indicator that the direct path fits within the available length. -/
theorem main :
    (∀ (p q : Plane) (L : ℝ), hopVolume 0 p q L = if dist p q ≤ L then 1 else 0) ∧
    (∀ (k : ℕ) (p q : Plane) (L : ℝ), hopVolume (k + 1) p q L =
      ∫⁻ x : Plane, hopVolume k x q (L - dist p x)) := by sorry

end OMA.S_mo_263861
