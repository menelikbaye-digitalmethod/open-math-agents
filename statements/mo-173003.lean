import Mathlib
/-! # Eigenvalue Gap Probability Through Method of Moments
Source: https://mathoverflow.net/questions/173003

A sufficient factorial-moment comparison criterion for convergence of gap
probabilities. N n and R n are the numbers of particles in a fixed test arc
for the candidate and reference processes, respectively. R may be the COE
reference process. Its gap probabilities are assumed to converge to p.
Matching factorial moments and a summable uniform majorant imply convergence
of the candidate gap probabilities to the same p. Apply at each test arc
(or rescaled arc) to obtain convergence of the first-particle survival functions.
No independence of particles or Carleman condition is required.
-/
namespace OMA.S_mo_173003
open MeasureTheory Filter
 theorem main : ∀ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
 (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
 (N : ℕ → Ω → ℕ) (R : ℕ → Ξ → ℕ)
 (hN : ∀ n, Measurable (N n)) (hR : ∀ n, Measurable (R n))
 (bN : ∀ n w, N n w ≤ n) (bR : ∀ n w, R n w ≤ n)
 (p : ℝ) (B : ℕ → ℝ),
 Summable B →
 (∀ k, Tendsto (fun n => (∫ w, ((N n w).choose k : ℝ) ∂μ) - (∫ w, ((R n w).choose k : ℝ) ∂ν)) atTop (nhds 0)) →
 (∀ n k, |(∫ w, ((N n w).choose k : ℝ) ∂μ) - (∫ w, ((R n w).choose k : ℝ) ∂ν)| ≤ B k) →
 Tendsto (fun n => ν.real {w | R n w = 0}) atTop (nhds p) →
 ((∀ n, μ.real {w | N n w = 0} = ∑ k ∈ Finset.range (n+1), (-1:ℝ)^k * ∫ w, ((N n w).choose k : ℝ) ∂μ) ∧
 Tendsto (fun n => μ.real {w | N n w = 0}) atTop (nhds p)) := by sorry
end OMA.S_mo_173003
