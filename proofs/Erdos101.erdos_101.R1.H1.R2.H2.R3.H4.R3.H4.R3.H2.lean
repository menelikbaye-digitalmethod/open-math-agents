-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R3.H4.R3.H2
-- Credit: @filandra (clone of merged proof of Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R2.H2.R2.H1)

import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R3
import Mathlib
-- Step Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R2.H2.R2
-- Credit: @weed1231
-- The double counting reuses the merged lemma pair_bound of reduction Erdos101.erdos_101.R1 (credit: ubuwaits).

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R3.H2 := by
  intro S A hA
  exact OMA.R_Erdos101_erdos_101_R1.pair_bound hA
