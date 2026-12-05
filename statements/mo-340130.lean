import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Beta

/-!
# Brownian occupation time above a random line

Source: https://mathoverflow.net/questions/340130
Credit: @koganei

The question asks whether each slope multiplier gives a symmetric beta law.
Both beta shape parameters must be positive. The time variable is integrated
against Lebesgue measure on the unit interval.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_340130

/-- Time spent strictly above the line joining zero to the scaled endpoint. -/
noncomputable def occupation {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  volume.real {t : ℝ | t ∈ Set.Icc 0 1 ∧ x * t * W 1 ω < W t.toNNReal ω}

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P → ∀ x : ℝ,
    ∃ y : ℝ, 0 < y ∧ HasLaw (occupation W x) (betaMeasure y y) P := by
  sorry

end OMA.S_mo_340130
