import Mathlib

/-!
# Waste mass between scheduled collections

Source: https://mathoverflow.net/questions/311348
Credit: @hristovassilev

The truck empties the site instantaneously every T time units. Independent Normal
batch masses arrive according to a homogeneous Poisson process of rate λ. The
clock variable x is elapsed time multiplied by λ, so a complete cycle has length
r = λ T in these units. At a fixed age the count has law Poisson(x). Conditional
on the count, independence makes the mass law the convolution of its batch laws.
The stationary observation convention is a uniformly sampled phase of the cycle.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OMA.S_mo_311348

/-- Distribution of the total mass of k independent batches with common law P. -/
noncomputable def batchSum (P : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | k + 1 => (batchSum P k).conv P

/-- Law since the last complete clearance, given the Poisson mean at that age. -/
noncomputable def siteLaw (x : ℝ≥0) (P : Measure ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ => (poissonMeasure x {k}) • batchSum P k

/-- First k+1 terms of the exponential series. -/
noncomputable def partialExp (k : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), x ^ i / (i.factorial : ℝ)

theorem main : ∀ (m : ℝ) (v : ℝ≥0) (S : Set ℝ), MeasurableSet S →
    (∀ x : ℝ≥0, siteLaw x (gaussianReal m v) S =
      ∑' k : ℕ, ENNReal.ofReal (Real.exp (-x) * (x : ℝ) ^ k / k.factorial) *
        gaussianReal (k * m) (k * v) S) ∧
    (∀ r : ℝ, 0 < r →
      (ENNReal.ofReal r)⁻¹ * (∫⁻ x in Ioc 0 r, siteLaw x.toNNReal (gaussianReal m v) S) =
        ∑' k : ℕ, ENNReal.ofReal ((1 - Real.exp (-r) * partialExp k r) / r) *
          gaussianReal (k * m) (k * v) S) := by
  sorry

end OMA.S_mo_311348
