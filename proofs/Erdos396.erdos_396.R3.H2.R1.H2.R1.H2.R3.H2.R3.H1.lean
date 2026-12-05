import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R3
-- Adapted for Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R3.H2.R3.H1 from the merged proof proofs/Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1.H3.R3.H1.lean (same hypothesis, Apache-2.0); credits below are kept.

/-! Floor doubling lower bound: 2 * (n / p^j) <= (2 * n) / p^j. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R3.H1 := by
  intro n p j hp
  have hpos : 0 < p ^ j := pow_pos hp j
  exact (Nat.le_div_iff_mul_le hpos).mpr (by
    have h := Nat.div_mul_le_self n (p ^ j)
    linarith)
