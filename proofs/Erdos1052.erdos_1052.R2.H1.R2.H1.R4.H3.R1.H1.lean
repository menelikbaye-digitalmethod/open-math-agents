import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1.H1 := by
  classical
  intro n hn q hq he hall
  have hp := Nat.prime_of_mem_primeFactors hq
  obtain ⟨hpos, hprod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hprod
  let f := fun r : ℕ => 1 + r ^ n.factorization r
  have hd : q ^ 2 ∣ ∏ r ∈ n.primeFactors, f r := by
    change q ^ 2 ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)
    rw [hprod]
    exact dvd_mul_of_dvd_right ((hp.pow_dvd_iff_le_factorization hpos.ne').2 he) 2
  obtain ⟨s, hs, hds⟩ := (hp.prime.dvd_finsetProd_iff f).1
    ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hd)
  have hsf := hall s hs hds
  have hfs : f s = 1 + s := by
    simp [f, (Finset.mem_filter.mp hsf).2.2]
  by_cases ht : q ∣ ∏ r ∈ n.primeFactors.erase s, f r
  · obtain ⟨t, htmem, hdt⟩ := (hp.prime.dvd_finsetProd_iff f).1 ht
    obtain ⟨hne, htm⟩ := Finset.mem_erase.mp htmem
    have htf := hall t htm hdt
    refine Or.inr ⟨s, hsf, t, htf, hne.symm, hfs ▸ hds, ?_⟩
    simpa [f, (Finset.mem_filter.mp htf).2.2] using hdt
  · rw [← Finset.mul_prod_erase _ f hs] at hd
    have hcop := (hp.coprime_iff_not_dvd.mpr ht).pow_left 2
    exact Or.inl ⟨s, hsf, hfs ▸ hcop.dvd_of_dvd_mul_right hd⟩
