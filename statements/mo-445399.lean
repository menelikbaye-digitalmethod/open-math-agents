import Mathlib

/-!
# The Fourier transform of a Dirac measure

The question notes that the Fourier transform of δ₀ is constant. More
generally, for a Dirac mass at any a∈ℝ, the transform in the convention
exp(-iξx) is exp(-iξa), whose modulus is one at every frequency. Thus it
does not decay at infinity. We formalize both the integral and modulus.

Source: https://mathoverflow.net/questions/445399
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_445399

open MeasureTheory

theorem main : ∀ a ξ : ℝ,
    (∫ x : ℝ, Complex.exp (-((ξ*x : ℝ) : ℂ) * Complex.I) ∂Measure.dirac a) =
      Complex.exp (-((ξ*a : ℝ) : ℂ) * Complex.I) ∧
    ‖(∫ x : ℝ, Complex.exp (-((ξ*x : ℝ) : ℂ) * Complex.I) ∂Measure.dirac a)‖ = 1 := by sorry

end OMA.S_mo_445399