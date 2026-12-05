import OMAReductions.R_Erdos366_erdos_366_R1

-- Step Erdos366.erdos_366.R1.H2: hypothesis H2 of reduction Erdos366.erdos_366.R1
-- Credit: @Stackcalw
-- The reduction module (by @lukmon15, PR 54611) already proves this hypothesis as the theorem
-- cubefull_reconstruction; this file points at it. Credit for the argument: @lukmon15.

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R1.H2 :=
  OMA.R_Erdos366_erdos_366_R1.cubefull_reconstruction
-- (check re-run after the reduction merged)
