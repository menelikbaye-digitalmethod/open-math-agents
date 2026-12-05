import Mathlib

/-! # Commutator with Hilbert transform
https://mathoverflow.net/questions/199464

Bounded-symbol estimate, stated for any bounded operator H on complex Lᵖ, hence in particular for the Hilbert transform. The symbol acts by pointwise multiplication.
-/
namespace OMA.S_mo_199464
open MeasureTheory
open scoped ENNReal

theorem main : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∀ (H : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ))
    (b : Lp ℂ ⊤ (volume : Measure ℝ)) (u : Lp ℂ p (volume : Measure ℝ)),
    ‖H (b • u) - b • H u‖ ≤ 2 * ‖H‖ * ‖b‖ * ‖u‖ := by sorry
end OMA.S_mo_199464
