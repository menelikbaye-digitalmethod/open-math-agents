import OMAReductions.R_Erdos396_erdos_396_R10_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R2.H1 := by
  intro k n p _ hp hd
  rw [Nat.descFactorial_eq_prod_range] at hd
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), hpi⟩
