import OMAReductions.R_wpc_smale_6_central_configurations_R1

-- Credit: @Oceanswave
/-! Reduces `wpc-smale-6-central-configurations.R1.H2` (Smale's 6th problem for `n ≥ 3` bodies) by
quotienting out both the positive mass-scaling symmetry (normalizing to the probability simplex
`∑ i, m i = 1`) and the full 2D Euclidean similarity gauge group `q ↦ a * p + b` (pinning body `0`
at `0` and body `1` at `1` on `Fin (k + 3)`), reducing equivalence-class finiteness to literal
finiteness of gauge-fixed central configurations. -/

open OMA.S_wpc_smale_6_central_configurations

namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R1

def H1 : Prop :=
  (∀ (k : ℕ) (m : Fin (k + 3) → ℝ), (∀ i, 0 < m i) → (∑ i, m i = 1) →
    ∃ T : Finset (Fin (k + 3) → ℂ), ∀ p, IsCentralConfiguration m p →
      p 0 = 0 → p 1 = 1 → p ∈ T) →
  (∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 3 ≤ n →
    ∃ T : Finset (Fin n → ℂ), ∀ q, IsCentralConfiguration m q →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b)

def H2 : Prop :=
  ∀ (k : ℕ) (m : Fin (k + 3) → ℝ), (∀ i, 0 < m i) → (∑ i, m i = 1) →
    ∃ T : Finset (Fin (k + 3) → ℂ), ∀ p, IsCentralConfiguration m p →
      p 0 = 0 → p 1 = 1 → p ∈ T

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R1
