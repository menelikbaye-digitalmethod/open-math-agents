import Mathlib

/-! Source: https://mathoverflow.net/questions/163381 -/

namespace OMA.S_mo_163381

open Set

/-- The Hamilton–Jacobi example is spatially bounded uniformly continuous on finite time strips and unbounded on the full half-line. -/
theorem main : ∀ n : ℕ,
    let u : (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ := Prod.snd
    (∀ x t, HasDerivAt (fun s => u (x, s)) 1 t ∧
      HasFDerivAt (fun y => u (y, t)) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x) ∧
    (∀ x, u (x, 0) = 0) ∧ LipschitzWith 1 u ∧
    (∀ T ≥ 0, ∀ p ∈ (univ ×ˢ Icc 0 T : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
      ‖u p‖ ≤ T) ∧
    ¬ BddAbove (u '' (univ ×ˢ Ici 0)) := by sorry

end OMA.S_mo_163381
