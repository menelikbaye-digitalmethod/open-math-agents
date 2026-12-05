import Mathlib

/-!
# Question on Power Spectral Density and Wiener-Khinchin theorem

Source: https://mathoverflow.net/questions/297866
Credit: @marcusbuffett
-/

namespace OMA.S_mo_297866

open scoped BigOperators

open MeasureTheory
open scoped ENNReal

/-- A jointly measurable second-order process with uniformly bounded
second moments has integrable sample paths on each fixed finite window,
almost surely. This makes the ordinary Fourier integral of the truncated
sample path available in the finite-window power spectrum. -/
theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ × Ω → ℝ), Measurable X →
      (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℝ, (∫⁻ ω, ‖X (t, ω)‖ₑ ^ 2 ∂P) ≤ C) →
      ∀ T : ℝ, ∀ᵐ ω ∂P,
        Integrable ((Set.Icc (-T) T).indicator (fun t => X (t, ω))) volume := by
  sorry

end OMA.S_mo_297866
