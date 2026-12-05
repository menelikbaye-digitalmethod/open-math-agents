import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2.H1 := fun n h => by
  have hd : 2 ^ (n.primeFactors.filter (· ≠ 2)).card ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq h, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
    rw [Finset.mem_filter] at hp
    exact even_iff_two_dvd.mp
      (odd_one.add_odd ((Nat.prime_of_mem_primeFactors hp.1).odd_of_ne_two hp.2).pow)
  have h2 := (padicValNat_dvd_iff_le (by linarith [h.2])).mp hd
  rwa [padicValNat.mul (by decide) h.2.ne', padicValNat.self (by decide), add_comm] at h2
