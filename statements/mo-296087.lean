import Mathlib

/-!
# Mean barycenter under symmetric weights

For any probability distribution on n>0 weights whose sum is almost
surely 1 and whose coordinate expectations are equal, the expected
weighted barycenter is the arithmetic mean of the vertices. This applies
to the symmetric uniform-simplex weights discussed in the question. We
formalize the expectation calculation, assuming integrability and equality
of coordinate expectations; we do not calculate the full distribution.

Source: https://mathoverflow.net/questions/296087
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_296087

open MeasureTheory

theorem main : ∀ (n : ℕ), 0 < n → ∀ (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Fin n → Ω → ℝ) (p : Fin n → ℝ),
    (∀ i, Integrable (w i) μ) →
    (∀ᵐ ω ∂μ, ∑ i, w i ω = 1) →
    (∀ i j, (∫ ω, w i ω ∂μ) = ∫ ω, w j ω ∂μ) →
    (∫ ω, ∑ i, p i * w i ω ∂μ) = (∑ i, p i) / (n : ℝ) := by sorry

end OMA.S_mo_296087