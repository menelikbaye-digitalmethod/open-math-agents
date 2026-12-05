import Mathlib

namespace OMA.S_mo_474708

noncomputable def heatKernel (t x : ℝ) : ℝ :=
  (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(x ^ 2) / (4 * t))

theorem main :
    (∀ (a b x z : ℝ), 0 < a → 0 < b →
      ∫ y : ℝ, heatKernel a (x - y) * heatKernel b (y - z) =
        heatKernel (a + b) (x - z)) ∧
    (∀ (a b x z : ℝ), 0 < a → 0 < b →
      ∫ y : ℝ, heatKernel a (x - y) * heatKernel b (z - y) =
        heatKernel (a + b) (x - z)) := by
  sorry

end OMA.S_mo_474708
