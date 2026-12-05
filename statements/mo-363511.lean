import Mathlib

/-!
# A strange convergence for a semigroup of operators

Source: https://mathoverflow.net/questions/363511
Credit: @marcusbuffett
-/

namespace OMA.S_mo_363511

open scoped BigOperators

open Filter MeasureTheory Set
open scoped Topology NNReal

noncomputable def differenceKernel (t : ℝ) (s : ℝ≥0) : ℝ :=
  (1 - Real.exp (-t * (s : ℝ))) / t

/-- Spectral-measure formulation of the limit in Simon's argument. Shift both
operators by a common lower bound so their spectral variables are nonnegative.
The domination hypothesis compares the difference quotients at |u| and u.
The second-moment hypothesis is u ∈ D(B); the conclusion at |u| is the
first-moment condition |u| ∈ Q(A), with the limit equal to the quadratic form. -/
theorem main : ∀ (μA μB : Measure ℝ≥0) [IsFiniteMeasure μA] [IsFiniteMeasure μB],
    Integrable (fun s : ℝ≥0 => (s : ℝ) ^ 2) μB →
    (∀ t : ℝ, 0 < t →
      (∫ s, differenceKernel t s ∂μA) ≤ ∫ s, differenceKernel t s ∂μB) →
    Integrable (fun s : ℝ≥0 => (s : ℝ)) μA ∧
    Tendsto (fun t => ∫ s, differenceKernel t s ∂μA) (𝓝[>] 0) (𝓝 (∫ s, (s : ℝ) ∂μA)) ∧
    (∫ s, (s : ℝ) ∂μA) ≤ ∫ s, (s : ℝ) ∂μB := by
  sorry

end OMA.S_mo_363511
