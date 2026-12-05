import Mathlib
/-! # Minimizing some H⁻¹ functional over (a subset of) probability densities in Rᵈ
https://mathoverflow.net/questions/171409

Dimension one specialization of the proposed existence assertion. The displayed kernel 1/|x-y|^(1-2) reduces to |x-y|.
-/
namespace OMA.S_mo_171409
open MeasureTheory

def K (M : ℝ) (u : ℝ → ℝ) : Prop := Integrable u ∧ (∀ᵐ x, 0 ≤ u x) ∧ (∫ x, u x) = 1 ∧ Integrable (fun x => x^2 * u x) ∧ (∫ x, x^2 * u x) ≤ M ∧ Integrable (fun x => u x * |Real.log (u x)|) ∧ (∫ x, u x * |Real.log (u x)|) ≤ M

noncomputable def F (u : ℝ → ℝ) : ENNReal := ∫⁻ x, ENNReal.ofReal ((deriv (fun z : ℝ => ∫ y, |z-y| * u y) x)^2)

theorem main : ∀ M : ℝ, 0 < M → ∃ u, K M u ∧ ∀ v, K M v → F u ≤ F v := by sorry
end OMA.S_mo_171409
