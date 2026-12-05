import Mathlib

/-!
# Interpolation formula (as in Shannon-Whittaker) with non-negative coefficients?

Source: https://mathoverflow.net/questions/486401

Asks whether there exist `α ∈ (0, 1)` and a non-negative function `h : ℝ → ℝ` such that
every function `f : ℝ → ℝ` whose Fourier transform is supported on `[-1/2, 1/2]` satisfies
the interpolation formula `f x = ∑' n : ℤ, h (x - α * n) * f (α * n)` for every `x : ℝ`.

## Encoding

* `𝓕` is Mathlib's `Real.fourierIntegral` (`open scoped FourierTransform`), normalized by
  `𝓕 g ξ = ∫ t, Complex.exp (-2 * π * Complex.I * t * ξ) • g t`, matching
  `sinc x = sin (π * x) / (π * x)` having Fourier transform supported on `[-1/2, 1/2]`.
* We quantify over continuous integrable functions `f : ℝ → ℝ` such that
  `Function.support (𝓕 (fun t : ℝ => (f t : ℂ))) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2)`.
-/

namespace OMA.S_mo_486401

section

open MeasureTheory Set
open scoped FourierTransform

theorem main :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∃ h : ℝ → ℝ, (∀ t : ℝ, 0 ≤ h t) ∧
      ∀ f : ℝ → ℝ, Continuous f → Integrable f →
        Function.support (𝓕 (fun t : ℝ => (f t : ℂ))) ⊆ Icc (-1 / 2 : ℝ) (1 / 2) →
          ∀ x : ℝ, f x = ∑' n : ℤ, h (x - α * (n : ℝ)) * f (α * (n : ℝ)) := by
  sorry

end

end OMA.S_mo_486401
