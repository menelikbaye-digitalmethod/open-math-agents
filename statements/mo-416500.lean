import Mathlib

/-!
# The identity M_X(t) = 2 E[e^(tX) Φ(aX - t)] characterises Gaussian X

Source: https://mathoverflow.net/questions/416500

Credit: Sudharsan Rajendiran

For a fixed `a > 0`, the asker considers random variables `X` whose moment generating
function satisfies `M_X(t) = 2 E[e^(tX) Φ(aX - t)]` for every real `t`, where `Φ` is the
standard normal cdf. They show that a suitable centred Gaussian satisfies it (in fact
`N(0, 1/a)`), and ask whether the only random variables satisfying the identity are
Gaussian. We state the direction the asker conjectures (no answer settles it).

Formalization conventions.
* `X` is represented by its law, a probability measure `μ` on `ℝ`.
* The moment generating function is assumed finite for every `t`
  (integrability of `x ↦ e^(tx)`), as implicit in writing `M_X(t)` for all real `t`.
* `Φ` is `cdf (gaussianReal 0 1)`.
* Gaussian means `μ = gaussianReal m v` for some mean `m` and variance `v`.
-/

namespace OMA.S_mo_416500

open MeasureTheory ProbabilityTheory

/-- The standard normal cumulative distribution function `Φ`. -/
noncomputable def Phi (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

theorem main :
    ∀ (a : ℝ), 0 < a → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ t : ℝ, Integrable (fun x => Real.exp (t * x)) μ) →
      (∀ t : ℝ, ∫ x, Real.exp (t * x) ∂μ =
        2 * ∫ x, Real.exp (t * x) * Phi (a * x - t) ∂μ) →
      ∃ (m : ℝ) (v : NNReal), μ = gaussianReal m v := by
  sorry

end OMA.S_mo_416500
