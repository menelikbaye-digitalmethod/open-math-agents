import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1

/-! A single carry makes the prime valuation positive. -/

-- Original proof by @Oceanswave.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1.H2 := by
  rintro n p hp ⟨j, hj, hc⟩
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n),
    Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b := j + Nat.log p (n + n) + 1) hp (by omega)]
  exact Finset.card_pos.mpr ⟨j, by simp only [Finset.mem_filter, Finset.mem_Ico]; omega⟩
