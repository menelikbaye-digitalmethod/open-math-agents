import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1

-- Reduction Erdos142.erdos_142.variants.lower.R10.H2.R1.H2.R1.H1.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: a set of naturals is free of k-term APs (Mathlib's encard definition) iff it contains no
--     a, a+d, ..., a+(k-1)d with d > 0. H2: the target with IsAPOfLengthFree replaced by that condition.

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1_H1_R1

open Real Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1 hiding H1 H2 main

def H1 : Prop :=
  ∀ (S : Set ℕ) (k : ℕ∞), S.IsAPOfLengthFree k ↔
    (k ≤ 1 ∨ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, (i : ℕ∞) < k → a + i * d ∈ S)

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    ((k : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (k : ℕ∞) → a₇ + i₇ * d₇ ∈ (A : Set ℕ)) →
    C < ((A.card : ℝ) / N) * (log N) ^ 2 →
    ∃ M a d : ℕ, 0 < M ∧ M < N ∧ 0 < d ∧ log N ≤ 2 * log M ∧
      4 * ((A.card : ℝ) / N) ≤
        (((Finset.Icc 1 M).filter (fun i => a + d * i ∈ A)).card : ℝ) / M

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1.H1
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1_H1_R1
