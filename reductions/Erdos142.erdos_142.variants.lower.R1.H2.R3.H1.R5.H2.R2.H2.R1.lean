import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R5.H2.R2.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: a set of naturals is free of k-term APs (Mathlib's encard definition) iff it contains no
--     a, a+d, ..., a+(k-1)d with d > 0. H2: the target with IsAPOfLengthFree replaced by that condition.

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2_H2_R1

open Erdos142 Finset Real
open scoped Classical
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2 hiding H1 H2 main

def H1 : Prop :=
  ∀ (S : Set ℕ) (k : ℕ∞), S.IsAPOfLengthFree k ↔
    (k ≤ 1 ∨ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, (i : ℕ∞) < k → a + i * d ∈ S)

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ γ ε : ℝ, 0 < γ ∧ 0 < ε ∧ ε < 1 ∧ ∃ N₀ : ℕ,
    ∀ n : ℕ, N₀ ≤ n →
      let N := (2 * n) ^ k
      let r := 2 ^ (k - 2) * n ^ (k - 1)
      ((((Finset.Icc 1 N).powersetCard r).filter
        (fun S : Finset ℕ => ((k : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (k : ℕ∞) → a₇ + i₇ * d₇ ∈ (S : Set ℕ)))).card : ℝ) ≤
        Real.exp (-γ * (r : ℝ) * Real.log (n : ℝ) ^ ε) * (N.choose r : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2_H2_R1
