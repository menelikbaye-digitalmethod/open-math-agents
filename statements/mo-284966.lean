import Mathlib
/-! # How to get/approximate the derivative of noisy time series?
https://mathoverflow.net/questions/284966

At fixed Euler step the observed slopes recover the simulated right hand side,
including its empirical uncentered second moment. There is no general finite
continuous-time target: for scalar zero drift an increment has the law of
σ √h times a standard normal, and the slope second moment diverges. -/
namespace OMA.S_mo_284966
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
theorem main :
 (∀ (d N : ℕ) (h : ℝ) (_ : 0 < h) (Q : Matrix (Fin d) (Fin d) ℝ)
    (x η : ℕ → Fin d → ℝ),
    (∀ k < N, x (k+1) = x k + h • (- Q.mulVec (x k) + η k)) →
    ∀ i j : Fin d,
    (∑ k ∈ Finset.range N, ((x (k+1) i - x k i)/h) * ((x (k+1) j - x k j)/h)) / N =
    (∑ k ∈ Finset.range N, (- Q.mulVec (x k) + η k) i * (- Q.mulVec (x k) + η k) j) / N) ∧
 (∀ σ : ℝ, 0 < σ → Tendsto (fun h : ℝ => ∫ z : ℝ, (σ * Real.sqrt h * z / h)^2 ∂gaussianReal 0 1) (𝓝[>] 0) atTop) := by sorry
end OMA.S_mo_284966
