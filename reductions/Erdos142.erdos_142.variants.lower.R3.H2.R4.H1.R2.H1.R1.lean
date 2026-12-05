import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2

-- Reduction Erdos142.erdos_142.variants.lower.R3.H2.R4.H1.R2.H1.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: a set of naturals is free of k-term APs (Mathlib's encard definition) iff it contains no
--     a, a+d, ..., a+(k-1)d with d > 0. H2: the target with IsAPOfLengthFree replaced by that condition.

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2_H1_R1

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2 hiding H1 H2 main

def H1 : Prop :=
  ∀ (S : Set ℕ) (k : ℕ∞), S.IsAPOfLengthFree k ↔
    (k ≤ 1 ∨ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, (i : ℕ∞) < k → a + i * d ∈ S)

def H2 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      ((4 : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (4 : ℕ∞) → a₇ + i₇ * d₇ ∈ (A : Set ℕ)) →
      (A.card : ℝ) ≤ C * N * Real.exp (-c * (Real.log N) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2.H1
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2_H1_R1
