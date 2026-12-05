import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2
import Mathlib

/-!
# Nested reduction of step """+cand+"""

The target is the dense balanced-halves/parity 4-AP density-increment step. H1 is the target
with exactly one substantive extra premise: the elementary log estimate
`1 < log (4N / |S|)` for every nonempty `S ⊆ [1, N]`. Deleting that single implication
recovers the target verbatim.

H2 is the proved complementary bridge: the negation of that estimate is impossible because
the imported parent reduction proves the estimate outright (`one_lt_log_four_div`).
`main` splits on the estimate and feeds the matching branch of H1 or H2 to the target.

Credit: @PetrouilFan
-/

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R2.H1.R4 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R2.H1
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R4

/-- Target with one substantive extra premise: the elementary log estimate. -/
def H1 : Prop :=
(∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N → 0 < S.card →
      (1 : ℝ) < Real.log (4 * (N : ℝ) / (S.card : ℝ))) →
  ∃ A B c0 : ℝ, 3 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → N ≤ S.card ^ 2 →
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 1 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + 1 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 2 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + 2 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 2 : ℕ) : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

/-- Complementary regime: the estimate's negation is impossible. -/
def H2 : Prop :=
¬ (∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N → 0 < S.card →
      (1 : ℝ) < Real.log (4 * (N : ℝ) / (S.card : ℝ))) →
  ∃ A B c0 : ℝ, 3 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → N ≤ S.card ^ 2 →
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 1 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + 1 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 2 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + 2 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 2 : ℕ) : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

lemma parent_log_estimate :
    ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N → 0 < S.card →
      (1 : ℝ) < Real.log (4 * (N : ℝ) / (S.card : ℝ)) := by
  intro N S hsub hpos
  exact OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2.one_lt_log_four_div hsub hpos

lemma log_estimate_bridge : H2 := by
  intro hnot
  exact False.elim (hnot parent_log_estimate)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2.H1 := by
  intro h1 h2
  by_cases h : ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N → 0 < S.card →
      (1 : ℝ) < Real.log (4 * (N : ℝ) / (S.card : ℝ))
  · exact h1 h
  · exact h2 h

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R4
