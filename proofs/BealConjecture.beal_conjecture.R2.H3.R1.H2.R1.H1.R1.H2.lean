import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1

/-! # Beal Conjecture (3,3,5) cube-gap step -/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1.H2 := by
  intro u v hv h
  rcases lt_or_ge u (v + 1) with hu | hu
  · have := Nat.pow_le_pow_left (Nat.lt_succ_iff.1 hu) 3; omega
  · have := Nat.pow_le_pow_left hu 3
    have : (v + 1) ^ 3 = v ^ 3 + 3 * v ^ 2 + 3 * v + 1 := by ring
    nlinarith [Nat.pos_of_ne_zero hv]
