import Mathlib

/-! The Gaussian example from the oscillatory-integral question: its full-line complex Fourier integral has the stated exponential decay, for real frequency. The half-line cosine identity and the general asymptotic question are not formalized here.
Source: https://mathoverflow.net/questions/253544
Formalization: AI-generated with Codex, submitted by @Genbox. -/
namespace OMA.S_mo_253544
open MeasureTheory
theorem main : ∀ (a : ℝ),
  (∫ t : ℝ, Complex.exp (Complex.I * (a : ℂ) * t) * Complex.exp (-(t : ℂ) ^ 2)) =
    (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-(a : ℂ) ^ 2 / 4) := by sorry
end OMA.S_mo_253544