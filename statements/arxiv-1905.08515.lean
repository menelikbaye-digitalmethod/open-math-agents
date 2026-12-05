import Mathlib

/-!
# Gaussian tail bound for the maximum of vaguelette noise coefficients

Miguel del Álamo and Axel Munk, *Total variation multiscale estimators for
linear inverse problems*, Proposition 2, Section 2.3.1.
https://arxiv.org/abs/1905.08515

The white-noise integrals against the finitely many vaguelettes have centered
Gaussian laws with variances equal to their squared L² norms. If these norms
are bounded by c₂, the probability that some absolute integral reaches c₂ t
is at most the number of vaguelettes times exp(−t²/2).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.S_arxiv_1905_08515

theorem main : ∀ {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure X)
    (u : ι → Lp ℝ 2 ν) (Z : ι → Ω → ℝ) (c t : ℝ),
    0 < c → 0 ≤ t →
    (∀ i, ‖u i‖ ≤ c) →
    (∀ i, Measurable (Z i)) →
    (∀ i, P.map (Z i) = gaussianReal 0 (‖u i‖₊ ^ 2)) →
    P {ω | ∃ i, c * t ≤ |Z i ω|} ≤
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  sorry

end OMA.S_arxiv_1905_08515
