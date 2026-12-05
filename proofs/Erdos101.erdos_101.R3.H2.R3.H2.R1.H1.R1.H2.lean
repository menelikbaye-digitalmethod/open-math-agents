import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R1.H1.R1
-- Credit: @futurum-dev

/-! The reduction file itself proves this hypothesis as the lemma vertical_lines_disjoint: a line through two distinct
points with equal first coordinate is a level set of that coordinate, and distinct level sets are disjoint. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1.H2 :=
  OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1.vertical_lines_disjoint
