import Mathlib

open MeasureTheory
open scoped Topology

namespace OMA.S_mo_392480

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℕ ‹MeasurableSpace Ω›)
      (X : ℕ → Ω → ℝ)
      (ρ c : ℝ),
      0 < ρ →
      ρ < 1 →
      0 < c →
      (∀ k ω, 0 ≤ X k ω) →
      (∀ k, Measurable[F k] (X k)) →
      (∀ k, Integrable (X k) μ) →
      (∀ k, μ[X (k + 1) | F k] ≤ᵐ[μ] fun ω => ρ * X k ω + c) →
      (∀ k M, 0 < M →
        (∫ ω, X k ω * (if M ≤ X k ω then (1 : ℝ) else 0) ∂μ) ≤
          (∫ ω, X k ω ∂μ) ∧
        (∫ ω, X k ω ∂μ) ≤
          ρ ^ k * (∫ ω, X 0 ω ∂μ) + c * (1 - ρ ^ k) / (1 - ρ)) ∧
      (∀ k, Filter.Tendsto
        (fun M : ℝ => ∫ ω, X k ω * (if M ≤ X k ω then (1 : ℝ) else 0) ∂μ)
        Filter.atTop (𝓝 (0 : ℝ))) := by
  sorry

end OMA.S_mo_392480
