import Mathlib

/-!
# The planar logarithmic energy identity

Source: https://mathoverflow.net/questions/138278
Credit: @xstreck1

The integrals on the complex plane use two-dimensional Lebesgue measure.
We use the unitary angular-frequency convention in dimension two, with kernel
exp(-i ⟨p,z⟩) and prefactor 1/(2π). This gives the coefficient 2π in the source.
The diagonal in the double integral and the origin in frequency space have measure zero.
-/

namespace OMA.S_mo_138278

open MeasureTheory
open scoped FourierTransform ContDiff

/-- Mathlib's Fourier transform evaluated at angular frequency and normalized in dimension two. -/
noncomputable def fourierHat (f : ℂ → ℝ) (p : ℂ) : ℂ :=
  (𝓕 (fun z : ℂ => (f z : ℂ))) (p / (2 * Real.pi)) / (2 * Real.pi)

/-- Logarithmic energy of a smooth compactly supported density of total mass zero. -/
theorem main : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∫ z : ℂ, f z) = 0 →
    (∫ z : ℂ, ∫ w : ℂ, f z * f w * Real.log (‖z - w‖⁻¹)) =
      2 * Real.pi * ∫ p : ℂ, ‖fourierHat f p / p‖ ^ 2 := by
  sorry

end OMA.S_mo_138278
