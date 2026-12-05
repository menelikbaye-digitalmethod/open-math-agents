import Mathlib

namespace OMA.S_mo_212339

noncomputable def heatKernel (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.rpow (4 * Real.pi * t) (-(d : ℝ) / 2) *
    Real.exp (-(‖x‖ ^ 2) / (4 * t))

theorem main :
    ∀ (d : ℕ) (α : ℝ), 0 < α →
      ∃ C : ℝ, 0 < C ∧
        ∀ (t : ℝ), 0 < t →
          ∀ (x y z : EuclideanSpace ℝ (Fin d)),
            ‖y - x‖ ≤ α * Real.sqrt t →
              heatKernel d t (y - z) ≤ C * heatKernel d (4 * t) (x - z) := by sorry

end OMA.S_mo_212339
