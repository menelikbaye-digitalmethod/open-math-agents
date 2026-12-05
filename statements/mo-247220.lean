import Mathlib

/-! MathOverflow 247220. Use the author's geometric description of the
Lévy distance by inscribed squares. Taking suprema allows rectangles
approaching a jump of a CDF and also allows an unbounded area. -/
namespace OMA.S_mo_247220
open MeasureTheory ProbabilityTheory

def rectangle (μ ν : Measure ℝ) (w h : ℝ) : Prop :=
  0 < w ∧ 0 < h ∧ ∃ x y : ℝ, ∀ t ∈ Set.Ioo x (x+w),
    min (cdf μ t) (cdf ν t) ≤ y ∧ y+h ≤ max (cdf μ t) (cdf ν t)

noncomputable def area (μ ν : Measure ℝ) : ENNReal :=
  sSup {a | ∃ w h : ℝ, rectangle μ ν w h ∧ a = ENNReal.ofReal w * ENNReal.ofReal h}

noncomputable def levy (μ ν : Measure ℝ) : ENNReal :=
  sSup {a | ∃ w : ℝ, rectangle μ ν w w ∧ a = ENNReal.ofReal w}

theorem main : ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    area μ ν ≤ levy μ ν ∧ levy μ ν ≤ (area μ ν) ^ (2 : ℝ)⁻¹ := by sorry

end OMA.S_mo_247220
