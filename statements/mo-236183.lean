import Mathlib

/-! # Generalizing the law of large numbers to multiple sets of samples
https://mathoverflow.net/questions/236183

For any measurable rule choosing a member of an iid block, bound the law
of the chosen point on every measurable test set in terms of the block size.
-/
namespace OMA.S_mo_236183
open MeasureTheory Set

theorem main : ∀ (m : ℕ), 1 ≤ m → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (Y : (Fin m → ℝ) → ℝ), Measurable Y → (∀ x, ∃ i, Y x = x i) →
    ∀ A : Set ℝ, MeasurableSet A →
      (μ A)^m ≤ (Measure.pi (fun _ : Fin m => μ)).map Y A ∧
      (Measure.pi (fun _ : Fin m => μ)).map Y A ≤ 1 - (1 - μ A)^m := by sorry

end OMA.S_mo_236183
