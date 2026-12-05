import Mathlib

/-! Source: https://mathoverflow.net/questions/487279 -/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace OMA.S_mo_487279

/-- Index the outcome n ≥ 1 by n − 1. -/
noncomputable def weight (i : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1))

noncomputable def law : Measure ℕ :=
  Measure.sum (fun i => weight i • Measure.dirac i)

noncomputable def averages (k i : ℕ) : ℝ :=
  (∑ j ∈ Finset.range k, ((i + 1).gcd (j + 1) : ℝ)) / k

noncomputable def gcdMean (i : ℕ) : ℝ :=
  ∑ d ∈ (i + 1).divisors, (d.totient : ℝ) / d

noncomputable def mean : ℝ :=
  ∑' i, (weight i).toReal * gcdMean i

/-- The limiting law is discrete. Its mean and variance are convergent series
in the divisor sum giving the average value of the gcd. -/
theorem main :
    IsProbabilityMeasure law ∧ TendstoInMeasure law averages atTop gcdMean ∧
    Measure.map gcdMean law = Measure.sum (fun i => weight i • Measure.dirac (gcdMean i)) ∧
    Integrable gcdMean law ∧ (∫ i, gcdMean i ∂law) = mean ∧
    Integrable (fun i => (gcdMean i - mean) ^ 2) law ∧
    (∫ i, (gcdMean i - mean) ^ 2 ∂law) =
      ∑' i, (weight i).toReal * (gcdMean i - mean) ^ 2 := by sorry

end OMA.S_mo_487279
