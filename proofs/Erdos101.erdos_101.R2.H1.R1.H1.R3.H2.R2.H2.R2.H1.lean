import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2.H1 := by
  intro A B h
  have hinter : A ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.mp h
  have hcard := Finset.card_union_add_card_inter A B
  rw [hinter, Finset.card_empty, add_zero] at hcard
  exact hcard
