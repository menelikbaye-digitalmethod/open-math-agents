import Mathlib

/-!
# A finite-area planar domain with no Poincaré–Wirtinger inequality

Source: https://mathoverflow.net/q/375813

The question asks for domains where the Poincaré–Wirtinger inequality fails.
The open connected region above the positive horizontal axis given by
x > 1 and 0 < y < x⁻² has area one and fails the inequality for every exponent
from 1 through infinity. The witnesses are smooth functions of the horizontal
coordinate, so the magnitude of the gradient is the absolute value of the
ordinary derivative.
-/

open Set MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace OMA.S_mo_375813

def cusp : Set (ℝ × ℝ) :=
  {z | 1 < z.1 ∧ 0 < z.2 ∧ z.2 < (z.1 ^ 2)⁻¹}

noncomputable def cuspVolume : Measure (ℝ × ℝ) := volume.restrict cusp

theorem main : IsOpen cusp ∧ IsConnected cusp ∧ volume cusp = 1 ∧
    ∀ p : ℝ≥0∞, 1 ≤ p → ∀ C : ℝ≥0,
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
        MemLp (fun z : ℝ × ℝ => f z.1) p cuspVolume ∧
        MemLp (fun z : ℝ × ℝ => deriv f z.1) p cuspVolume ∧
        (C : ℝ≥0∞) * eLpNorm (fun z : ℝ × ℝ => deriv f z.1) p cuspVolume <
          eLpNorm (fun z : ℝ × ℝ => f z.1 - ∫ w, f w.1 ∂cuspVolume) p cuspVolume := by
  sorry

end OMA.S_mo_375813
