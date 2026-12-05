import Mathlib

/-!
The question asks about Egoroff's theorem. This file states it for real functions on ℝ with
Lebesgue measure: if measurable fₙ converge to g almost everywhere on a measurable set s of finite
measure, then for every ε > 0 they converge uniformly on s minus a set of measure at most ε.

Source: https://mathoverflow.net/questions/291976
-/

namespace OMA.S_mo_291976

open MeasureTheory

/-- Egoroff's theorem on ℝ. -/
theorem main : ∀ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (s : Set ℝ) (ε : ℝ), (∀ n, StronglyMeasurable (f n)) →
    StronglyMeasurable g → MeasurableSet s → volume s ≠ ⊤ →
    (∀ᵐ x ∂volume, x ∈ s → Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (g x))) → 0 < ε →
    ∃ t ⊆ s, MeasurableSet t ∧ volume t ≤ ENNReal.ofReal ε ∧
      TendstoUniformlyOn f g Filter.atTop (s \ t) := by
  sorry

end OMA.S_mo_291976
