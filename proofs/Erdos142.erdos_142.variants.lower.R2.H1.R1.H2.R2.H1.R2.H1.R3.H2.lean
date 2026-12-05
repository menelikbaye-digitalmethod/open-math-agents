import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3
import Mathlib
open Nat

open Finset


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3.H2 := by
  intro N A h
  have hE := Nat.pow_le_pow_left (le_card_add_mul_addEnergy A A) 2
  rw [addEnergy_eq_card_filter, ← image_add_product] at hE
  rcases Nat.eq_zero_or_pos A.card with hz | hp
  · simp [hz]
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [hE, mul_le_mul_right
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2) h]
