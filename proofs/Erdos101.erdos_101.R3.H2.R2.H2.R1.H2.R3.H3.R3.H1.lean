import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R3

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3.R3

/-! Bound each term by M (Finset.sum_le_sum). The sum of the constant M over I is then M times the card of I. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R3.H1 := by
  intro I f M h
  calc ∑ i ∈ I, f i ≤ ∑ _i ∈ I, M := Finset.sum_le_sum h
    _ = M * I.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
