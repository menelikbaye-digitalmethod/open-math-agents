import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1
import Mathlib

/-!
# Saving beyond one logarithm for long progressions: constant and exponent trade

Reduces `Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R1.H2` (for every `K` some `k ≥ K`, `C > 0` and `ε > 0` with
`|S| ≤ C * N / (log N) ^ (1 + ε)` for every `k`-AP-free `S ⊆ [1, N]`, `N` large) to:

1. `H1` (absorbing the constant): for every real `C` and `δ > 0`, eventually in `N`,
   `C * N / (log N) ^ (1 + 2 δ) ≤ N / (log N) ^ (1 + δ)`, because `(log N) ^ δ → ∞`.
2. `H2`: for every `K` some `k ≥ K`, a real `C` and `δ > 0` with
   `|S| ≤ C * N / (log N) ^ (1 + 2 δ)` for every `k`-AP-free `S ⊆ [1, N]`, `N` large.

`main` takes the constant `1` and `ε = δ`, and combines the two eventual statements.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1_H2_R1

open Erdos142 Filter Real

/-- A constant factor is absorbed by an extra power `(log N) ^ δ`. -/
def H1 : Prop :=
  ∀ C δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    C * (N : ℝ) / Real.log (N : ℝ) ^ (1 + 2 * δ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 + δ)

/-- The bound with exponent `1 + 2 δ` and an arbitrary constant. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ C δ : ℝ, 0 < δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree k →
      (S.card : ℝ) ≤ C * (N : ℝ) / log (N : ℝ) ^ (1 + 2 * δ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, C, δ, hδ, hev⟩ := h2 K
  refine ⟨k, hK, 1, δ, one_pos, hδ, ?_⟩
  filter_upwards [hev, h1 C δ hδ] with N hN hc S hS hfree
  rw [one_mul]
  exact (hN S hS hfree).trans hc

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1_H2_R1
