import Mathlib
/-! # Which stationary varifolds have non-integer density?
https://mathoverflow.net/questions/383674

Arclength coordinates on the three radial segments in the open unit disk with outward unit directions e₁,e₂,-(e₁+e₂)/√2. Use tangential derivative coordinates for the first variation. The primitive of gᵢ vanishing at the outer endpoint has vertex value -∫gᵢ. These three values are the projections of one ambient vector precisely when their weighted sum with coefficients (1,1,√2) vanishes. Bounded measurable profiles give the Lipschitz test formulation (equivalently by smoothing on the edges). Endpoints have zero length measure.
-/
namespace OMA.S_mo_383674
open MeasureTheory Set
noncomputable abbrev len := volume.restrict (Ioo (0:ℝ) 1)
noncomputable def stationary (w : Fin 3 → ℝ → ℝ) : Prop := ∀ g : Fin 3 → ℝ → ℝ, (∀ i, Measurable (g i)) → (∃ C : ℝ, ∀ i t, |g i t| ≤ C) → (∫ t, g 0 t ∂len) + (∫ t, g 1 t ∂len) + Real.sqrt 2 * (∫ t, g 2 t ∂len) = 0 → (∑ i, ∫ t, w i t * g i t ∂len) = 0
theorem main : ∃ w : Fin 3 → ℝ → ℝ, (∃ d > (0:ℝ), ∀ i t, d ≤ w i t) ∧ (∀ i, Integrable (w i) len) ∧ stationary w ∧ ¬ ∃ m : Fin 3 → ℝ → ℝ, (∀ i, Integrable (m i) len) ∧ (∀ i, ∀ᵐ t ∂len, ∃ n : ℕ, m i t = n) ∧ (0 < ∫ t, m 0 t ∂len) ∧ stationary m := by sorry
end OMA.S_mo_383674
