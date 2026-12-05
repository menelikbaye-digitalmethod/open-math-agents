import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R3

theorem dz_lbF (n k : ℕ) (hn : n ≠ 0) (h : 2 ^ k ∣ n) : k ≤ n.factorization 2 :=
  (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp h

theorem dz_g3 : ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  intro n hn h
  have hd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h, ← Finset.prod_const]
    refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ ?_)
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors))
    intro p hp
    have hp2 := Finset.ne_of_mem_erase hp
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have := Nat.odd_iff.mp ((hpp.odd_of_ne_two hp2).pow (n := n.factorization p))
    omega
  have := dz_lbF _ _ (by omega) hd
  rw [Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at this
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R3.H3 := dz_g3
