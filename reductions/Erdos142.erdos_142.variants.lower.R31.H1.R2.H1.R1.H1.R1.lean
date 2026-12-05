import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1

/-! Transfer a cyclic density estimate to dyadic blocks of natural numbers. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1

open Finset

/-- Quantitative cyclic progression theorem for groups of power-of-two order. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 0 → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (m : ℕ) (B : Finset (ZMod (2 ^ m))), (B : Set (ZMod (2 ^ m))).IsAPOfLengthFree k →
      (B.card : ℝ) * (m : ℝ) ^ 2 ≤ D * (2 : ℝ) ^ m

/-- An interval shorter than half the modulus embeds without creating
progressions, since adjacent signed differences then lift uniquely. -/
def H2 : Prop :=
  ∀ (k p : ℕ), 3 ≤ k → ∀ A : Finset ℕ, (∀ a ∈ A, 2 * a < p) →
    (A : Set ℕ).IsAPOfLengthFree k →
    ∃ B : Finset (ZMod p), B.card = A.card ∧ (B : Set (ZMod p)).IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1.H1 := by
  intro hcyc hemb k hk he
  obtain ⟨D, hD, hbound⟩ := hcyc k hk he
  refine ⟨4 * D, by positivity, ?_⟩
  intro A hf j
  let S := A ∩ Ico (2 ^ j) (2 ^ (j + 1))
  have hsub : S ⊆ A := inter_subset_left
  have hfree : (S : Set ℕ).IsAPOfLengthFree k :=
    fun T hT hAP => hf T (hT.trans hsub) hAP
  obtain ⟨B, hc, hb⟩ := hemb k (2 ^ (j + 2)) hk S (by
    intro a ha
    have h := (mem_Ico.mp (mem_inter.mp ha).2).2
    rw [pow_succ (2 : ℕ) (j + 1)]
    omega) hfree
  have h := hbound (j + 2) B hb
  rw [hc, pow_add] at h
  push_cast at h
  change (S.card : ℝ) / _ ≤ _
  have hprod : (S.card : ℝ) * ((j : ℝ) + 1) * (j + 2) ≤
      S.card * ((j : ℝ) + 2) ^ 2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card)
      (show (0 : ℝ) ≤ j + 2 by positivity)]
  field_simp
  nlinarith

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1
