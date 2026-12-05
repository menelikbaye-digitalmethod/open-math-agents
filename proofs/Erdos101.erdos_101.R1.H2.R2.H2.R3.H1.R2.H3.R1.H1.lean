import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2_H3_R1
import Mathlib
-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2.H3.R1
-- Credit: @weed1231
-- The pencil bound reuses the merged lemma pencil_bound of reduction Erdos101.erdos_101.R1 (credit: ubuwaits).

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2_H3_R1.H1 := by
  intro S A hA p hp
  exact OMA.R_Erdos101_erdos_101_R1.pencil_bound hA hp
