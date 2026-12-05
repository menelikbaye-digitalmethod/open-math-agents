import Mathlib

/-!
# Weak triangle inequality for Rényi divergence

Jason M. Altschuler and Sinho Chewi, *Faster high-accuracy log-concave sampling
via algorithmic warm starts*, Lemma 2.7.
https://arxiv.org/abs/2302.10249

A Rényi divergence of order q greater than one is bounded by the weighted
sum of two divergences at higher orders. The statement allows infinite
divergences, including when absolute continuity fails.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_arxiv_2302_10249

noncomputable def renyiMoment {α : Type} [MeasurableSpace α]
    (q : ℝ) (μ ν : Measure α) : ℝ≥0∞ :=
  open Classical in
  if μ ≪ ν then ∫⁻ x, μ.rnDeriv ν x ^ q ∂ν else ⊤

noncomputable def renyi {α : Type} [MeasurableSpace α]
    (q : ℝ) (μ ν : Measure α) : EReal :=
  (((q - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (renyiMoment q μ ν)

theorem main : ∀ {α : Type} [MeasurableSpace α] (μ ν π : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (q l : ℝ), 1 < q → 0 < l → l < 1 →
    renyi q μ π ≤
      ((((q - l) / (q - 1)) : ℝ) : EReal) * renyi (q / l) μ ν +
        renyi ((q - l) / (1 - l)) ν π := by
  sorry

end OMA.S_arxiv_2302_10249
