import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R2.H1: a prime square dividing 2^a + 1 divides 2n (prod_eq_two_mul of reduction
-- Erdos1052.erdos_1052.R1), hence n, so the prime is 3; but a is even, so 2^a + 1 is 2 mod 3.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2.H1 := by
  intro n hn huniq _ hmod
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hdvd
  obtain ⟨m, hm⟩ : ∃ m, padicValNat 2 n = 2 * (m + 1) := ⟨padicValNat 2 n / 2 - 1, by omega⟩
  have h3 : (2 ^ padicValNat 2 n + 1) % 3 = 2 := by rw [hm, pow_mul]; simp [Nat.add_mod, Nat.pow_mod]
  have h2 : (2 ^ padicValNat 2 n + 1) % 2 = 1 := by rw [hm]; simp [Nat.add_mod, Nat.pow_mod]
  have hq2 : q ≠ 2 := by rintro rfl; have := (dvd_mul_right 2 2).trans hdvd; omega
  have hd2 : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _
      (Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hn.2.ne'⟩)
  rw [Nat.factorization_def n Nat.prime_two, add_comm] at hd2
  obtain rfl := (huniq q).1 ⟨hq, hq2, (Nat.Coprime.pow_left 2 ((Nat.coprime_primes hq Nat.prime_two).2
    hq2)).dvd_of_dvd_mul_left (by rw [pow_two]; exact hdvd.trans hd2)⟩
  have := (dvd_mul_right 3 3).trans hdvd
  omega
