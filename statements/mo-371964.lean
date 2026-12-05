import Mathlib

/-!
# Expectations of a Gaussian with covariance matrix C

Source: https://mathoverflow.net/questions/371964

MathOverflow #371964 asks for a characterization of real-valued functions on the space of
symmetric positive definite matrices of the form `Φ(C) = E[F(X)]` where `X ~ N(0, C)`.
Edit and Edit 2 specifically ask whether `det(C)` can be represented in this form, noting
that an answer shows `det(C)` is not of this form even for `n = 2`.

We formalize the existence claim for `n = 2` (to be refuted by `OMA.disproof`): there exists
a measurable function `F : EuclideanSpace ℝ (Fin 2) → ℝ` that is integrable with respect to
every centered multivariate Gaussian `N(0, C)` with `2 × 2` symmetric positive definite
covariance matrix `C`, such that `E_{X ~ N(0, C)}[F(X)] = det C` for all `C ≻ 0`.

## Encoding

* Vectors in `ℝ^2` are modeled as `EuclideanSpace ℝ (Fin 2)`.
* Symmetric positive definite `2 × 2` real matrices are `C : Matrix (Fin 2) (Fin 2) ℝ`
  satisfying `C.PosDef`.
* The centered Gaussian distribution `N(0, C)` is `ProbabilityTheory.multivariateGaussian 0 C`.
-/

namespace OMA.S_mo_371964

open MeasureTheory ProbabilityTheory

/-- **MathOverflow #371964** (Edit / Edit 2, `n = 2`): existence of a measurable function
`F : EuclideanSpace ℝ (Fin 2) → ℝ` integrable with respect to every centered 2D Gaussian
`N(0, C)` (`C` positive definite) such that `E_{X ~ N(0, C)}[F(X)] = det C` for all
positive definite `2 × 2` real matrices `C`. (False; settled by `OMA.disproof`.) -/
theorem main :
    ∃ F : EuclideanSpace ℝ (Fin 2) → ℝ,
      Measurable F ∧
      ∀ C : Matrix (Fin 2) (Fin 2) ℝ, C.PosDef →
        Integrable F (multivariateGaussian 0 C) ∧
        ∫ x, F x ∂(multivariateGaussian 0 C) = C.det := by
  sorry

end OMA.S_mo_371964
