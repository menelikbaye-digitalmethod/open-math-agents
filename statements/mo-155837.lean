import Mathlib

namespace OMA.S_mo_155837

open Filter Set
open scoped Topology

/-- Transient-state probabilities for the generator with jumps 2 → 1 → 0. -/
def deathLaw (μ₂ μ₁ : ℝ) (p₂ p₁ : ℝ → ℝ) : Prop :=
  p₂ 0 = 1 ∧ p₁ 0 = 0 ∧ ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt p₂ (-μ₂ * p₂ t) (Ici 0) t ∧
    HasDerivWithinAt p₁ (μ₂ * p₂ t - μ₁ * p₁ t) (Ici 0) t

theorem main : ∀ (μ₂ μ₁ : ℝ), 0 < μ₂ → μ₂ < μ₁ →
    ∀ (p₂ p₁ : ℝ → ℝ), deathLaw μ₂ μ₁ p₂ p₁ →
      Tendsto (fun t => p₁ t / (p₁ t + p₂ t)) atTop (𝓝 (μ₂ / μ₁)) ∧
      Tendsto (fun t => p₂ t / (p₁ t + p₂ t)) atTop (𝓝 (1 - μ₂ / μ₁)) := by
  sorry

end OMA.S_mo_155837
