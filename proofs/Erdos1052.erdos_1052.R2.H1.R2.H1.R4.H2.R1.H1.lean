import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1.H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1.H1 := by
  intro S f t q e ht hq hd hc
  rw [← Finset.mul_prod_erase S f ht] at hd
  have hcop : Nat.Coprime (q ^ e) (∏ r ∈ S.erase t, f r) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun r hr =>
      (Nat.Prime.coprime_iff_not_dvd hq).mpr (hc r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr)))
  exact hcop.dvd_of_dvd_mul_right hd
