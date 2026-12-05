import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R3
-- Credit: @weed1231
-- n - i is a positive multiple of p, so p ≤ n - i ≤ n.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3.H1 := by
  intro n p i hin hd
  have := Nat.le_of_dvd (by omega) hd
  omega
