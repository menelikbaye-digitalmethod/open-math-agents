import Mathlib

open MeasureTheory Set
open scoped BigOperators

namespace OMA.S_mo_289174

/-- The conditional-mean expression on the unit interval is bounded above by the
second moment. No positive universal factor gives a reverse bound, even for finite
probability distributions (represented by their weights and values below).
Source: https://mathoverflow.net/questions/289174 -/
theorem main :
    (∀ (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ]
      (S : Set (Icc (0 : ℝ) 1)), MeasurableSet S →
        (∫ x in S, (x : ℝ) ∂μ) ^ 2 / (μ S).toReal ≤ ∫ x, (x : ℝ) ^ 2 ∂μ) ∧
    (∀ c : ℝ, 0 < c →
      ∃ (n : ℕ) (w x : ℕ → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
        (∑ i ∈ Finset.range n, w i) = 1 ∧
        0 < (∑ i ∈ Finset.range n, w i * x i ^ 2) ∧
        ∀ S : Finset ℕ, S ⊆ Finset.range n →
          (∑ i ∈ S, w i * x i) ^ 2 / (∑ i ∈ S, w i) <
            c * (∑ i ∈ Finset.range n, w i * x i ^ 2)) := by
  sorry

end OMA.S_mo_289174
