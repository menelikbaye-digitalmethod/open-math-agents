import Mathlib

/-!
# Deciding whether or not an exponentially distributed random variable exists in a set via the use of a "black box" function

Source: https://mathoverflow.net/questions/112703
Credit: @marcusbuffett
-/

namespace OMA.S_mo_112703

open scoped BigOperators

open MeasureTheory ProbabilityTheory Set

/-- Survival function of one draw from the uniform mixture. -/
noncomputable def mixtureTail (N : ℕ) (rates : Fin N → ℝ) (t : ℝ) : ℝ :=
  (∑ j, Real.exp (-(rates j) * t)) / N

/-- Declare the target present if at least one draw exceeds the threshold.
These explicit threshold and sample size formulas bound each error by δ.
The separation hypothesis applies to every rate other than the target. -/
theorem main : ∀ (N : ℕ) (target w δ : ℝ),
    0 < N → 0 < target → 0 < w → w < 1 → 0 < δ → δ < 1 →
    let C := (N : ℝ) * Real.log (1 / δ) + 1
    let t := Real.log (C / δ) / (target / w - target)
    let m := ⌈(N : ℝ) * Real.log (1 / δ) * Real.exp (target * t)⌉₊
    0 ≤ t ∧ ∀ (rates : Fin N → ℝ), (∀ j, rates j = target ∨ target / w ≤ rates j) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin m → Ω → ℝ), (∀ j, Measurable (X j)) → iIndepFun X μ →
        (∀ j, μ.real (X j ⁻¹' Ioi t) = mixtureTail N rates t) →
        ((∀ j, rates j ≠ target) → μ.real (⋃ j, X j ⁻¹' Ioi t) ≤ δ) ∧
        ((∃ j, rates j = target) → μ.real (⋂ j, X j ⁻¹' Iic t) ≤ δ) := by
  sorry

end OMA.S_mo_112703
