import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R1.H3 := by
  classical
  intro n p hn hp hp2
  have hpos : 0 < n := hn.2
  have h1 := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdiv : ∀ q ∈ n.primeFactors.filter (fun q => p ∣ q ^ n.factorization q + 1),
      p ∣ 1 + q ^ n.factorization q := by
    intro q hq
    rw [add_comm]
    exact (Finset.mem_filter.mp hq).2
  have hdvd : p ^ (n.primeFactors.filter
      (fun q => p ∣ q ^ n.factorization q + 1)).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hdiv).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  rw [hp.pow_dvd_iff_le_factorization (by omega), Nat.factorization_mul (by norm_num) hpos.ne',
    Finsupp.add_apply] at hdvd
  have h2 : (2 : ℕ).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  omega
