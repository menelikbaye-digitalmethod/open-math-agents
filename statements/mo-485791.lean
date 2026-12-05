import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_485791

/-- The least size of a finite subcover, with value infinity if none exists. -/
private noncomputable def subcoverSize (n₀ : ℕ) (x : ℕ → UnitAddCircle) : ℝ≥0∞ :=
  sInf {k | ∃ s : Finset ℕ, k = s.card ∧ (∀ n ∈ s, n₀ ≤ n) ∧
    ∀ t : UnitAddCircle, ∃ n ∈ s, t ∈ Metric.ball (x n) (1 / (n : ℝ))}

/-- MathOverflow 485791. Independent uniform centers on the circle of
circumference one, with open balls of radius one over the index. -/
theorem main :
    ∀ n₀ : ℕ, 1 < n₀ →
      (∫⁻ x, subcoverSize n₀ x
        ∂(Measure.infinitePi (fun _ : ℕ => (volume : Measure UnitAddCircle)))) < ⊤ := by
  sorry

end OMA.S_mo_485791
