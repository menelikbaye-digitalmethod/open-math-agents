import Mathlib
/-! # Hausdorff Measure on the Affine Grassmannian
https://mathoverflow.net/questions/489505

Counterexample in the simpler product metric space requested in the question. -/
namespace OMA.S_mo_489505
open MeasureTheory Set
open scoped ENNReal
theorem main : ¬ ∃ (a b : ℝ) (c : ENNReal), 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ a + b = 1 ∧ 0 < c ∧ ∀ (A B : Set ℝ), MeasurableSet A → MeasurableSet B → μH[1] (A ×ˢ B) = c * μH[a] A * μH[b] B := by sorry
end OMA.S_mo_489505
