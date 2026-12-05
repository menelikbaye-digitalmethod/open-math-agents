import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1

/-! Squaring the sumset-energy inequality gives the required fifth-power bound. -/

-- Original proof by @rgoldman73-dev, with a later shortening by Devin AI.

open Finset
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1.H2 := by
  intro A hsum
  have h := le_card_add_mul_addEnergy A A
  rw [addEnergy_eq_card_filter, ← image_add_product, ← pow_add] at h
  have hsq := Nat.pow_le_pow_left h 2
  simp only [mul_pow, ← pow_mul] at hsq
  by_cases hA : A.card = 0
  · simp [hA]
  · refine le_of_mul_le_mul_left ?_ (show 0 < A.card ^ 3 by positivity)
    rw [← pow_add]
    exact hsq.trans (Nat.mul_le_mul_right _ hsum)
