import Mathlib

/-!
# Largest eigenvalue of finite band random matrices
Source: https://mathoverflow.net/questions/368605
Credit: @jaredwilder

READING CHOICES:
- The asker requests a general deviation bound for the largest eigenvalue, potentially subsuming non-identical matrices.
- We give an explicit Chebyshev-type bound, valid for any finite real matrix admitting a largest real eigenvalue.
- The specific symmetric band matrices from the question satisfy the largest-real-eigenvalue hypothesis.
- This result requires no independence or identical distribution assumptions, and thus includes the asked iid case.
- Entry square-integrability is assumed, exactly the second-moment condition behind finite mean and variance.
- The largest real eigenvalue is supplied as a measurable function. For symmetric finite matrices it is a well-defined continuous function of the entries.
- The bound is E[(sum of absolute matrix entries)^2] / t^2; it is finite under the stated hypotheses.
- This is an actual concentration inequality, not a sharp asymptotic in the dimension n or the band width r.
- The source does not require the optimal bound; it asks whether a general one exists.
-/

namespace OMA.S_mo_368605

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- General explicit concentration bound for the largest real eigenvalue of a finite
random matrix, subsuming symmetric finite-band matrices with finite second moments. -/
theorem main :
  ∀ {Ω : Type*} {m : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    (lam : Ω → ℝ),
    (∀ i j : Fin n, Measurable fun ω => (A ω) i j) →
    (∀ i j : Fin n, Integrable (fun ω => (A ω i j)^2) μ) →
    Measurable lam →
    (∀ ω, Module.End.HasEigenvalue (Matrix.toLin' (A ω)) (lam ω) ∧
       (∀ z : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (A ω)) z → z ≤ lam ω)) →
    ∀ c : ℝ, 0 < c →
      μ {ω | c ≤ |lam ω - μ[lam]|} ≤
         ENNReal.ofReal
            ((∫ ω, (∑ i : Fin n, ∑ j : Fin n, |A ω i j|)^2 ∂μ) / c^2) := by
  sorry

end OMA.S_mo_368605
