import Mathlib

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_299216

noncomputable def momentScore {ι : Type*} (variance third : ι → ℝ) (A : Finset ι) : ℝ :=
  (∑ i ∈ A, third i) ^ 2 / (∑ i ∈ A, variance i) ^ 3

theorem main :
    (∀ (ι : Type*) [Fintype ι] [Nonempty ι] (variance third : ι → ℝ),
      (∀ i, 0 < variance i) → (∀ i, 0 < third i) →
      ∃ A : Finset ι, A.Nonempty ∧
        (∀ B : Finset ι, B.Nonempty → momentScore variance third A ≤ momentScore variance third B) ∧
        ∀ i, i ∈ A ↔ third i / variance i <
          3 * (∑ j ∈ A, third j) / (2 * (∑ j ∈ A, variance j))) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (F G : ℝ → ℝ) (ε : ℝ),
      (∀ z, Integrable (fun y => F (z-y)) μ) →
      (∀ z, Integrable (fun y => G (z-y)) μ) →
      (∀ z, |F z - G z| ≤ ε) →
      ∀ z, |(∫ y, F (z-y) ∂μ) - (∫ y, G (z-y) ∂μ)| ≤ ε) := by
  sorry

end OMA.S_mo_299216
