import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @futurum-dev
-- The statement is proved inside the reduction file itself (theorem ordered_algebraic_core, credit @ChristFollower873461).

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1.ordered_algebraic_core
