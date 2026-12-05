import Mathlib

/-! # Compute the smoothing of functions
Source: https://mathoverflow.net/questions/204430

Gaussian Monte Carlo quadrature: use the same procedure for every measurable
integrand, without a continuity assumption. The first conclusion is almost-sure
convergence under Gaussian integrability. The second gives a finite sample error
bound when the integrand is square integrable. `S` is the covariance matrix.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace OMA.S_mo_204430

theorem main :
    ∀ (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ),
    S.PosDef → ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ), Measurable g →
    let μ := multivariateGaussian y S
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let avg := fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) =>
      (∑ i ∈ Finset.range n, g (x i)) / (n : ℝ)
    (Integrable g μ →
      ∀ᵐ x ∂P, Filter.Tendsto (fun n => avg n x) Filter.atTop (nhds (∫ z, g z ∂μ))) ∧
    (MemLp g 2 μ → ∀ (n : ℕ), 0 < n → ∀ (ε : ℝ), 0 < ε →
      P {x | ε ≤ |avg n x - ∫ z, g z ∂μ|} ≤
        ENNReal.ofReal (Var[g; μ] / ((n : ℝ) * ε ^ 2))) := by sorry

end OMA.S_mo_204430
