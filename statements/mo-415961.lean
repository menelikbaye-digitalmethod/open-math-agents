import Mathlib

/-!
# The inversion formula for the square root of a positive function

Source: https://mathoverflow.net/questions/415961
Credit: @chalu72

The question (posed by ABB): let `f ∈ L¹(ℝ)`. Suppose that `f̂`, the Fourier transform of `f`, is a
positive function in `C₀(ℝ)`. Does there exist any function `g ∈ L¹(ℝ)` with `|ĝ|² = f̂`?

`main` is the affirmative answer for every such `f`.

Reading of the source:
* functions are complex valued and `L¹(ℝ)` is with respect to Lebesgue measure;
* positive means that `f̂(ξ)` is a nonnegative real number for every `ξ`; the asker restates the
  hypothesis as `f̂ ≥ 0` in a comment;
* membership of `f̂` in `C₀(ℝ)` is not a hypothesis of its own: it holds for every `f ∈ L¹(ℝ)` by
  the Riemann-Lebesgue lemma;
* the Fourier transform is the one of Mathlib (`FourierTransform.fourier`, written `𝓕`), which on
  `ℝ` is `ξ ↦ ∫ exp(-2πi x ξ) f(x) dx`. A different
  normalization rescales `ξ` and multiplies `f̂` by a positive constant, and gives an equivalent
  statement.

The page has no answer.
-/

namespace OMA.S_mo_415961

open MeasureTheory

theorem main :
    ∀ f : ℝ → ℂ, Integrable f →
      (∀ ξ : ℝ, 0 ≤ (FourierTransform.fourier f ξ).re ∧ (FourierTransform.fourier f ξ).im = 0) →
      ∃ g : ℝ → ℂ, Integrable g ∧
        ∀ ξ : ℝ, ((‖FourierTransform.fourier g ξ‖ ^ 2 : ℝ) : ℂ) = FourierTransform.fourier f ξ := by
  sorry

end OMA.S_mo_415961
