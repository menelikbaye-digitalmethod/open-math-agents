import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped ENNReal

namespace OMA.S_arxiv_2511_16208

-- Miller and Tian, arXiv:2511.16208, Lemma 5.2.
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ℝ≥0∞) (hY : Measurable Y) (a : ℝ≥0∞)
    (ha : 0 < a) (haFinite : a ≠ ⊤) (p : ℝ) (hp : 1 ≤ p),
    (∫⁻ ω, Set.indicator {ω | a ≤ Y ω} Y ω ∂μ) ≤
      a ^ (1 - p) * ∫⁻ ω, Y ω ^ p ∂μ := by
  sorry

end OMA.S_arxiv_2511_16208
