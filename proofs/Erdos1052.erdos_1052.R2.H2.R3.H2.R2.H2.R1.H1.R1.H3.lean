import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R1
-- Credit: @DPS0340
-- For each odd prime p of n, 1 + p^e is even, so 2^(number of odd primes) divides the product,
-- which is 2n; hence that number is at most the 2-adic valuation of 2n, i.e. v_2(n) + 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1.H3 := by
  intro n hn hprod
  set O := n.primeFactors.erase 2 with hO
  have hdvd1 : (2 : ℕ) ^ O.card ∣ ∏ p ∈ O, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hodd : Odd p := hpp.eq_two_or_odd'.resolve_left hp2
    exact even_iff_two_dvd.mp (Odd.add_odd odd_one (hodd.pow))
  have hdvd2 : ∏ p ∈ O, (1 + p ^ n.factorization p) ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _)
  have hdvd : (2 : ℕ) ^ O.card ∣ 2 * n := hprod ▸ hdvd1.trans hdvd2
  have h2n : 2 * n ≠ 0 := by omega
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization h2n).mp hdvd
  rw [Nat.factorization_mul (by norm_num) hn.ne'] at hle
  simpa [Nat.Prime.factorization_self Nat.prime_two, add_comm] using hle
