import OMAReductions.R_Erdos396_erdos_396_R4

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4.H1 :=
  fun _ _ n p h =>
    (p.pow_dvd_iff_le_factorization n.centralBinom_ne_zero).1
      (h.trans n.succ_dvd_centralBinom)
