import Mathlib

/-!
# Data processing for approximate warm starts

Ewan Davies, Holden Lee, Juspreet Singh Sandhu, and Jonathan Shi,
*Weak Poincaré Inequalities via Approximate Stochastic Localization: Application to
Sampling the Sherrington-Kirkpatrick Model*, Proposition 7.3(i).
https://arxiv.org/abs/2607.08160

The witness in Definition 7.1 is a probability measure within total variation
distance ε of the starting law and dominated by B times the target law.
Measurable pushforward preserves both bounds with the same parameters.
-/

namespace OMA.S_arxiv_2607_08160

open MeasureTheory
open scoped NNReal

def IsWarmStart {α : Type*} [MeasurableSpace α] (initial target : Measure α)
    (B : ℝ≥0) (ε : ℝ) : Prop :=
  ∃ witness : Measure α, IsProbabilityMeasure witness ∧
    witness ≤ B • target ∧
    ∀ s : Set α, MeasurableSet s → |initial.real s - witness.real s| ≤ ε

theorem main : ∀ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (T : α → β) (hT : Measurable T) (initial target : Measure α)
    [IsProbabilityMeasure initial] [IsProbabilityMeasure target]
    (B : ℝ≥0) (ε : ℝ) (h : IsWarmStart initial target B ε),
    IsWarmStart (initial.map T) (target.map T) B ε := by
  sorry

end OMA.S_arxiv_2607_08160
