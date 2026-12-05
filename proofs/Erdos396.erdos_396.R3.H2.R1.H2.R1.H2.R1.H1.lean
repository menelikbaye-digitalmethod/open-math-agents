import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R1
-- Credit: @weed1231
-- Each n - i (i ≤ k < n) is positive and below p, so p does not divide it: every term is zero.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k p hkn hnp
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  omega
