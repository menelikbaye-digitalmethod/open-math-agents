import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1.H1 := by
  intro k k' n hk h p hp
  exact (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hk 1))).trans (h p hp)
