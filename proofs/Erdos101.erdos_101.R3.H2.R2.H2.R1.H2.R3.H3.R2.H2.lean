import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2.H2 := by
  intro I f k h
  calc k * I.card = ∑ i ∈ I, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ I, f i := Finset.sum_le_sum h
