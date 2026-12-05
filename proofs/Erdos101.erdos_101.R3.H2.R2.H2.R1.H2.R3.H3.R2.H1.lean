import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3.R2.H1: disjoint planar union additivity.
-- Credit: @synrize
-- A direct application of Finset.card_union_of_disjoint.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2.H1 := by
  intro A B h
  exact Finset.card_union_of_disjoint h
