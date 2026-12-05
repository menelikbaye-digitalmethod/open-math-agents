import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1
import Mathlib

/-!
# Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R1.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R1.H2
Credit: @SSmurf

The bound for k-AP-free subsets of range N follows from the same bound for r k N
(the largest k-AP-free subset of [1, N]) for all large N (H1), together with the elementary
bridge (H2): a k-AP-free A in range N shifts by one into [1, N], so |A| is at most r k N.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R2

open Erdos142 Filter Real

/-- For every k at least 6, r k N times exp(c log(N)^ε) is at most N for all large N. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) * exp (c * log (N : ℝ) ^ ε) ≤ (N : ℝ)

/-- Bridge: a subset of range N with no k-term progression has at most r k N elements. -/
def H2 : Prop :=
  ∀ k N : ℕ, 1 < k → ∀ A : Finset ℕ, A ⊆ Finset.range N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A) → A.card ≤ r k N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨c, ε, hc, hε, hev⟩ := h1 k hk
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, c, ε, hc, hε, fun N hN A hA hfree => ?_⟩
  have hle : (A.card : ℝ) ≤ (r k N : ℝ) := by exact_mod_cast h2 k N (by omega) A hA hfree
  calc (A.card : ℝ) * exp (c * log (N : ℝ) ^ ε)
      ≤ (r k N : ℝ) * exp (c * log (N : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_right hle (exp_pos _).le
    _ ≤ (N : ℝ) := hN₀ N hN

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R2
