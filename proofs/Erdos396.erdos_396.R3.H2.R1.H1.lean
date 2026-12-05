import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1

-- Credit: @DPS0340 for the original proof.
-- Since n + 1 divides the central binomial coefficient, Kummer counts at least L carries.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1.H1 := by
  intro p n L hp _ hd
  have h := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
    (hd.trans (Nat.succ_dvd_centralBinom n))
  simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_of_le (Nat.log_le_self p (n+n)))] using h
