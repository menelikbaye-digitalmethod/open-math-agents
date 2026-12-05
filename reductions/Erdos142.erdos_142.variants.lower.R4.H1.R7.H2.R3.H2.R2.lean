import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3
import Mathlib

/-!
# Dyadic density bound for long progressions, up to a constant factor

Reduces `Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R3.H2` (for every `K` some `k ≥ K` and
`ε > 0` with `r k (2 ^ j) ≤ 2 ^ j / j ^ (1 + ε)` for all large `j`) to:

1. `H1` (absorbing the constant): for every real `C` and `δ > 0`, eventually in `j`,
   `C * 2 ^ j / j ^ (1 + 2 δ) ≤ 2 ^ j / j ^ (1 + δ)`, because `j ^ δ → ∞`.
2. `H2` (the bound with an implied constant): for every `K` some `k ≥ K`, `δ > 0` and `C` with
   `r k (2 ^ j) ≤ C * 2 ^ j / j ^ (1 + 2 δ)` for all large `j`.

`main` takes `ε = δ` from `H2` and combines the two eventual statements.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3_H2_R2

open Erdos142 Filter Real

/-- A constant factor is absorbed by an extra power `j ^ δ`. -/
def H1 : Prop :=
  ∀ C δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop,
    C * (2 : ℝ) ^ j / (j : ℝ) ^ (1 + 2 * δ) ≤ (2 : ℝ) ^ j / (j : ℝ) ^ (1 + δ)

/-- The dyadic density bound for long progressions with an implied constant. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ j : ℕ in atTop,
    (r k (2 ^ j) : ℝ) ≤ C * (2 : ℝ) ^ j / (j : ℝ) ^ (1 + 2 * δ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, δ, C, hδ, hev⟩ := h2 K
  refine ⟨k, hK, δ, hδ, ?_⟩
  filter_upwards [hev, h1 C δ hδ] with j hj hc
  exact hj.trans hc

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3_H2_R2
