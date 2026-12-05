import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R3

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R1.H1.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R1.H1.R3
-- Credit: @josusanmartin
-- p at most sqrt x gives p times p at most x.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R3.H1 := by
  intro p x h
  rw [sq]
  exact Nat.le_sqrt.mp h
