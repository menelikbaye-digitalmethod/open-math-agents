import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R1

-- core divisibility argument adapted from fast-1 (PieLord757/claude-code), notes/reuse-library/fast1-e1052-odd-primes-le-v2.lean
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R1.H3 := by
  intro n hpos heq
  have hne : 2 * n ≠ 0 := by omega
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← heq]
    calc 2 ^ (n.primeFactors.erase 2).card = ∏ _p ∈ n.primeFactors.erase 2, 2 :=
          (Finset.prod_const 2).symm
      _ ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => by
            obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
            have hpp := Nat.prime_of_mem_primeFactors hpf
            obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hp2).pow (n := n.factorization p)
            exact ⟨k + 1, by omega⟩)
      _ ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _)
  have h2 := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hdvd
  rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at h2
  omega
