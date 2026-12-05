import Mathlib

open MeasureTheory Set
open scoped ContDiff SchwartzMap ComplexConjugate

/-!
MathOverflow 293662 asks for a frequency-only normalization of the wavelet
bispectrum that reproduces the third moment. All triple integrals here are
ordinary absolutely integrable integrals with Lebesgue product measure.
See https://mathoverflow.net/questions/293662/.
-/

namespace OMA.S_mo_293662

/-- The wavelet transform with the argument and scale normalization of MathOverflow 293662. -/
noncomputable def wavelet (ψ : ℝ → ℂ) (x : ℝ → ℝ) (ξ t : ℝ) : ℂ :=
  ∫ u : ℝ, (x u:ℂ)*ψ (ξ*(u-t))

noncomputable def weightedBispectrum (ψ : ℝ → ℂ) (x : ℝ → ℝ) (w : ℝ × ℝ → ℂ)
    (p : (ℝ × ℝ) × ℝ) : ℂ :=
  wavelet ψ x p.1.1 p.2 * wavelet ψ x p.1.2 p.2 * conj (wavelet ψ x (p.1.1+p.1.2) p.2) * w p.1

noncomputable def scaleTimeVolume : Measure ((ℝ × ℝ) × ℝ) :=
  (volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)

/-- Odd wavelets and even signals give a vanishing weighted bispectrum. A
nonzero admissible Schwartz wavelet and a compact smooth signal obstruct the proposed identity. -/
theorem main :
    (∀ (ψ : ℝ → ℂ) (x : ℝ → ℝ), (∀ u, ψ (-u) = -ψ u) → (∀ u, x (-u) = x u) →
      ∀ w : ℝ × ℝ → ℂ, Integrable (weightedBispectrum ψ x w) scaleTimeVolume →
        (∫ p, weightedBispectrum ψ x w p ∂scaleTimeVolume) = 0) ∧
    (∃ (ψ : 𝓢(ℝ,ℂ)) (x : ℝ → ℝ), ψ ≠ 0 ∧ (∫ u : ℝ, ψ u) = 0 ∧
      (∀ u, (ψ (-u)).re = (ψ u).re ∧ (ψ (-u)).im = -(ψ u).im) ∧
      ContDiff ℝ ∞ x ∧ HasCompactSupport x ∧ (0 < ∫ t : ℝ, x t^3) ∧
      (∀ ξ t : ℝ, Integrable (fun u : ℝ => (x u:ℂ)*ψ (ξ*(u-t)))) ∧
      (∀ w : ℝ × ℝ → ℂ, Integrable (weightedBispectrum ψ x w) scaleTimeVolume →
        (∫ p, weightedBispectrum ψ x w p ∂scaleTimeVolume) = 0)) := by
  sorry

end OMA.S_mo_293662
