import OMAReductions.R_Erdos396_erdos_396_R5_H3_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R3_H2_R1.H1 := by
  intro p n j hp hj
  have hlog : Nat.log p (n + n) < 2 * n + 1 := by
    have := Nat.log_le_self p (n + n)
    omega
  have hfac : n.centralBinom.factorization p =
      ((Finset.Icc 1 (2 * n)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    simpa only [Finset.Ico_add_one_right_eq_Icc, two_mul] using
      (Nat.factorization_choose' (n := n) (k := n) hp hlog)
  have hlo : 1 ≤ j := by
    by_contra! h
    have : j = 0 := by omega
    subst j
    rw [pow_zero, Nat.mod_one, Nat.mul_zero] at hj
    omega
  have hhi : j ≤ 2 * n :=
    (Nat.lt_pow_self hp.one_lt).le.trans (hj.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n), hfac]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hj⟩⟩
