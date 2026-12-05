import Mathlib

/-!
# Injectivity of a convolution operator

Source: https://mathoverflow.net/questions/471273

Let `p, μ, ν` be probability density functions on `ℝ` satisfying `∫ y, p (y - x) * ν y = μ x`
for all `x`, such that `p, μ, ν` are infinitely divisible and have everywhere non-vanishing
Fourier transforms. Consider the convolution operator `T : L^2(μ) → L^2(ν)` given by
`(T f)(y) = (f * p)(y) = ∫ t, f t * p (y - t)`. The question asks whether `T` must be
injective.

Translation choices:
* `IsPDF q` asserts `q : ℝ → ℝ` is measurable, nonnegative, and has total integral `1`.
* Infinite divisibility (`IsInfDivPDF q`) means that for every `n : ℕ` (`n + 1` factors),
  there is a probability density `g` whose `(n + 1)`-fold convolution `lconvPow (ofReal ∘ g) n`
  agrees with `ofReal ∘ q` almost everywhere.
* `T f = 0` in `L^2(ν)` is expressed as `∫ y, (∫ t, f t * p (y - t)) ^ 2 * ν y = 0`, and
  `f = 0` in `L^2(μ)` as `∫ x, f x ^ 2 * μ x = 0`.
-/

namespace OMA.S_mo_471273

open MeasureTheory
open scoped ENNReal

/-- A measurable probability density function on `ℝ`. -/
def IsPDF (q : ℝ → ℝ) : Prop :=
  Measurable q ∧ (∀ x : ℝ, 0 ≤ q x) ∧ ∫ x : ℝ, q x = 1

/-- The `(n + 1)`-fold additive Lebesgue convolution power of `φ : ℝ → ℝ≥0∞`. -/
noncomputable def lconvPow (φ : ℝ → ℝ≥0∞) : ℕ → (ℝ → ℝ≥0∞)
  | 0 => φ
  | n + 1 => MeasureTheory.lconvolution (lconvPow φ n) φ volume

/-- Infinite divisibility of a probability density function on `ℝ`: for every `n ≥ 1`
(indexed as `n - 1 : ℕ`), there exists a PDF `g` whose `n`-fold convolution equals `q` a.e. -/
def IsInfDivPDF (q : ℝ → ℝ) : Prop :=
  IsPDF q ∧ ∀ n : ℕ, ∃ g : ℝ → ℝ, IsPDF g ∧
    lconvPow (fun x => ENNReal.ofReal (g x)) n =ᵐ[volume] (fun x => ENNReal.ofReal (q x))

/-- The Fourier transform (characteristic function) of `q : ℝ → ℝ`. -/
noncomputable def fourierTransform (q : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * (q x : ℂ)

theorem main :
    ∀ (p μ ν : ℝ → ℝ),
      IsInfDivPDF p → IsInfDivPDF μ → IsInfDivPDF ν →
      (∀ x : ℝ, ∫ y : ℝ, p (y - x) * ν y = μ x) →
      (∀ ξ : ℝ, fourierTransform p ξ ≠ 0) →
      (∀ ξ : ℝ, fourierTransform μ ξ ≠ 0) →
      (∀ ξ : ℝ, fourierTransform ν ξ ≠ 0) →
      ∀ (f : ℝ → ℝ), Measurable f → Integrable (fun x => f x ^ 2 * μ x) →
        (∫ y : ℝ, (∫ t : ℝ, f t * p (y - t)) ^ 2 * ν y = 0) →
        (∫ x : ℝ, f x ^ 2 * μ x = 0) := by
  sorry

end OMA.S_mo_471273
