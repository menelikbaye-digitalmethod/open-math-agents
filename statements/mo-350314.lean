import Mathlib

/-!
# Approximate multivariate Gaussian integration by parts

Source: https://mathoverflow.net/questions/350314
Credit: @harryxo

The question asks for a multivariate version of the approximate Gaussian
integration-by-parts inequality for a centered random variable. In the
multivariate Gaussian identity, the correction for the coordinate (i)
is the pairing of the expected derivative with row (i) of the covariance
matrix. The estimate below bounds the error for an arbitrary centered
random vector by twice the Hessian bound times the third absolute moment.

Formalization notes:
* `EuclideanSpace ℝ (Fin n)` carries the Euclidean norm. `MemLp Z 3 μ`
  gives an almost-everywhere measurable vector with finite third absolute
  moment, and its Bochner integral is the mean.
* For centered `Z`, the (i)-th covariance row is the vector
  `∫ ω, (Z ω i) • Z ω ∂μ`. Evaluating the Fréchet derivative at this row
  is the covariance-weighted sum of partial derivatives.
* `fderiv ℝ (fderiv ℝ f)` is the Hessian with its operator norm.
  The bound is stated with a nonstrict inequality so it also applies
  when the Hessian bound or the third moment is zero.
* The covariance may be singular, and the coordinates need no
  independence assumption.
-/

namespace OMA.S_mo_350314

open MeasureTheory

abbrev Vector (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main :
    ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Z : Ω → Vector n) (f : Vector n → ℝ) (M : ℝ),
      MemLp Z 3 μ →
      (∫ ω, Z ω ∂μ) = 0 →
      ContDiff ℝ 2 f →
      (∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) →
      ∀ i : Fin n,
        |(∫ ω, Z ω i * f (Z ω) ∂μ) -
          (∫ ω, fderiv ℝ f (Z ω) (∫ s, (Z s i) • Z s ∂μ) ∂μ)| ≤
        2 * M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
  sorry

end OMA.S_mo_350314
