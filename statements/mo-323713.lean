import Mathlib

open MeasureTheory

namespace OMA.S_mo_323713

private def unitInterval : Set ℝ := Set.Icc 0 1

private noncomputable def partialSum (f : unitInterval → ℝ → ℝ) (r x : ℝ) : ℝ :=
  ∑' t : unitInterval, if (t : ℝ) ≤ r then f t x else 0

/-- MathOverflow 323713. Each f_r is positive at one point of [0,1].
If the full sum is finite at each point and each point receives positive
contributions from a dense set of indices, is the partial sum discontinuous
at almost every point for almost every endpoint r? -/
theorem main : ∀ f : unitInterval → ℝ → ℝ,
    (∀ r, ∃ x ∈ unitInterval,
      0 < f r x ∧ ∀ y ∈ unitInterval, y ≠ x → f r y = 0) →
    (∀ x ∈ unitInterval, Summable (fun r => f r x)) →
    (∀ x ∈ unitInterval,
      unitInterval ⊆ closure {r : ℝ | ∃ t : unitInterval, (t : ℝ) = r ∧ 0 < f t x}) →
    ∀ᵐ r ∂(volume.restrict unitInterval), ∀ᵐ x ∂(volume.restrict unitInterval),
      ¬ ContinuousWithinAt (partialSum f r) unitInterval x := by
  sorry

end OMA.S_mo_323713
