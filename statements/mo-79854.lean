import Mathlib

/-! Positive normalized trace moments of sampled metric distance matrices on
a fixed bounded space. Source: https://mathoverflow.net/questions/79854/. -/

namespace OMA.S_mo_79854
open MeasureTheory Filter
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X]

noncomputable def scaled (x : ℕ → X) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ dist (x i) (x j) / n

/-- Independence is unnecessary for the bounded-distance moment estimate.
The random statistic is assumed integrable under the given probability law.
Sample size is n+1 and the positive exponent is p+1. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sample : Ω → ℕ → X) {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b : X, dist a b ≤ D)
    (p : ℕ)
    (_hint : ∀ n : ℕ, Integrable (fun ω ↦
      ((scaled (sample ω) (n+1))^(p+1)).trace / (n+1 : ℕ)) μ),
    Tendsto (fun n : ℕ ↦ ∫ ω, ((scaled (sample ω) (n+1))^(p+1)).trace /
      (n+1 : ℕ) ∂μ) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_79854
