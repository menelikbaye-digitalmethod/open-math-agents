import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R1

/-! Original proof: @futurum-dev; shortened by @P46V using Codex. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1.H1 := by
  intro B M T hB hM hT
  have hs := Nat.sqrt_le (M * T)
  generalize Nat.sqrt (M * T) = s at hs ⊢
  have h3 : 3 * (B * s) ≤ T := by
    apply Nat.mul_self_le_mul_self_iff.mp
    nlinarith [Nat.mul_le_mul_left (9 * B ^ 2) hs, Nat.mul_le_mul_right T hT]
  suffices s + 1 ≤ T / B by omega
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  nlinarith [Nat.le_mul_self B, Nat.le_mul_of_pos_right (9 * B ^ 2) hM]
