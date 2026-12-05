import Mathlib

/-!
The question asks about the dominated convergence theorem. This file states it for real functions
on ℝ with Lebesgue measure: if Fₙ → f almost everywhere and |Fₙ| ≤ g almost everywhere for an
integrable g, then ∫ Fₙ → ∫ f.

Source: https://mathoverflow.net/questions/343476
-/

namespace OMA.S_mo_343476

open MeasureTheory

/-- Lebesgue's dominated convergence theorem on ℝ. -/
theorem main : ∀ (F : ℕ → ℝ → ℝ) (f g : ℝ → ℝ), (∀ n, AEStronglyMeasurable (F n) volume) →
    Integrable g volume → (∀ n, ∀ᵐ x ∂volume, ‖F n x‖ ≤ g x) →
    (∀ᵐ x ∂volume, Filter.Tendsto (fun n => F n x) Filter.atTop (nhds (f x))) →
    Filter.Tendsto (fun n => ∫ x, F n x) Filter.atTop (nhds (∫ x, f x)) := by
  sorry

end OMA.S_mo_343476
