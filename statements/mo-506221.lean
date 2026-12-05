import Mathlib

/-!
# A sharp constant for holomorphic functions on the unit disk

Problem posed by user67184 on MathOverflow (CC BY-SA 4.0).
https://mathoverflow.net/questions/506221
Formalization: @willtucker42

The functions below have domain `ℂ` for convenience. The hypotheses and integrals
use only their restrictions to the open unit disk.
-/

namespace OMA.S_mo_506221

open MeasureTheory

def disk : Set ℂ := Metric.ball 0 1

noncomputable def normalizedAreaIntegral (f : ℂ → ℝ) : ℝ :=
  (∫ z in disk, f z) / Real.pi

noncomputable def ratio (h : ℂ → ℂ) : ℝ :=
  Real.sqrt 2 * normalizedAreaIntegral (fun z ↦ ‖h z‖ * |(h z).re|) /
    normalizedAreaIntegral (fun z ↦ ‖h z‖ ^ 2)

theorem main :
    sSup {r : ℝ | ∃ h : ℂ → ℂ, DifferentiableOn ℂ h disk ∧ h 0 = 0 ∧
      MemLp h 2 (volume.restrict disk) ∧ (∃ z ∈ disk, h z ≠ 0) ∧ r = ratio h} = 1 := by
  sorry

end OMA.S_mo_506221
