import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R5

-- Step Erdos1052.erdos_1052.R5.H2.R5.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R5.H2.R5
-- Credit: @ChristFollower873461

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R5.H1 := by
  intro n hn ha2
  by_contra hlt
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hbal := OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R5.prod_primeFactors_pow_self hn0
  rw [← Finset.mul_prod_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hbal hself
  have hpow2 : 4 ≤ 2 ^ padicValNat 2 n :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by norm_num) ha2
  have hcard : (n.primeFactors.erase 2).card ≤ 1 := by omega
  interval_cases hc : (n.primeFactors.erase 2).card
  · have hemp : n.primeFactors.erase 2 = ∅ := Finset.card_eq_zero.mp hc
    rw [hemp, Finset.prod_empty, mul_one] at hbal hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    have hp_er : p ∈ n.primeFactors.erase 2 := by rw [hp]; exact Finset.mem_singleton_self p
    have hp_ne2 : p ≠ 2 := Finset.ne_of_mem_erase hp_er
    have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp_er
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_ge3 : 3 ≤ p := lt_of_le_of_ne hp_prime.two_le hp_ne2.symm
    have he_pos : 1 ≤ n.factorization p :=
      hp_prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_mem)
    have hpe_ge3 : 3 ≤ p ^ n.factorization p :=
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ p ^ 1 := Nat.pow_le_pow_left hp_ge3 1
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (by omega) he_pos
    rw [hp, Finset.prod_singleton] at hbal hself
    set A := 2 ^ padicValNat 2 n
    set B := p ^ n.factorization p
    have h1 : 4 * B ≤ A * B := Nat.mul_le_mul_right B hpow2
    have h2 : A * 3 ≤ A * B := Nat.mul_le_mul_left A hpe_ge3
    have hexp : (1 + A) * (1 + B) = 1 + A + B + A * B := by ring
    rw [← hself, hexp] at hbal
    omega
