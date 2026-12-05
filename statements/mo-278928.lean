import Mathlib

/-!
# Uniform bounds for the Fourier transform difference of a cutoff reciprocal

Source: https://mathoverflow.net/questions/278928

For a smooth cutoff β supported on [−1, 1] and identically 1 near zero, put
b(s) = (1 − β(s)) / s. The question asks whether the difference of Fourier
transform values at T(τ − 1/2) and T(τ + 1/2) is bounded for every real τ,
and how the bound depends on T.

Formalization notes:
* The point s = 0 takes the smooth extension value 0, since the numerator
  vanishes on an entire neighborhood.
* The Fourier transform is taken in L². The function g supplies a pointwise
  representative, so the bound includes the two exceptional frequencies.
* Mathlib uses the exponential with factor −2πi, so we divide the source
  frequencies by 2π. The constant can depend on β and is uniform above a
  positive threshold T₀, reflecting the large-T regime of the question.
-/

open MeasureTheory Set
open scoped FourierTransform ContDiff

namespace OMA.S_mo_278928

noncomputable def cutoffReciprocal (β : ℝ → ℝ) (s : ℝ) : ℂ :=
  ((1 - β s) / s : ℝ)

theorem main : ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β →
    (∀ s ∉ Icc (-1 : ℝ) 1, β s = 0) →
    (∃ δ > 0, ∀ s : ℝ, |s| < δ → β s = 1) →
    ∃ (hb : MemLp (cutoffReciprocal β) 2 (volume : Measure ℝ))
      (g : ℝ → ℂ) (C : ℝ),
      ((𝓕 (hb.toLp (cutoffReciprocal β)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
        =ᵐ[volume] g ∧
      ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ≥ T₀, ∀ τ : ℝ,
        ‖g (T * (τ - 1 / 2) / (2 * Real.pi)) -
          g (T * (τ + 1 / 2) / (2 * Real.pi))‖ ≤ C := by
  sorry

end OMA.S_mo_278928
