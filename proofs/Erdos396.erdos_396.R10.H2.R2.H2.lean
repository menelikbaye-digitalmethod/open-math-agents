import OMAReductions.R_Erdos396_erdos_396_R10_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R2.H2 := by
  intro n p hp
  have hlog : Nat.log p (n + n) < 2 * n + 1 := by
    have := Nat.log_le_self p (n + n)
    omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  have hc := Nat.factorization_choose' (n := n) (k := n) hp hlog
  simpa only [Finset.Ico_add_one_right_eq_Icc, two_mul] using hc.symm
