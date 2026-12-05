import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R3

-- Reduction Erdos142.erdos_142.variants.lower.R10.H1.R3.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: a set of naturals is free of k-term APs (Mathlib's encard definition) iff it contains no
--     a, a+d, ..., a+(k-1)d with d > 0. H2: the target with IsAPOfLengthFree replaced by that condition.

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1

open Erdos142 Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3 hiding H1 H2 main

def H1 : Prop :=
  ∀ (S : Set ℕ) (k : ℕ∞), S.IsAPOfLengthFree k ↔
    (k ≤ 1 ∨ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, (i : ℕ∞) < k → a + i * d ∈ S)

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 2 = 0 → ∀ᶠ N : ℕ in atTop,
    ∀ (q : ℕ) (c : ℕ → Fin q),
      (∀ i, ((k : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (k : ℕ∞) → a₇ + i₇ * d₇ ∈ {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = i})) →
      (log N) ^ 4 ≤ (q : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1
