import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R2

-- Step Erdos1052.erdos_1052.R4.H1.R1.H1.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H1.R1.H1.R2.H2.R2
-- Credit: @josusanmartin
-- Two distinct prime factors both exceeding the square root of m would have a product exceeding m, yet their product divides m.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R2.H1 := by
  intro m
  rw [Finset.card_le_one]
  intro p hp q hq
  by_contra hne
  obtain ⟨hpf, hp2⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqf, hq2⟩ := Finset.mem_filter.mp hq
  have hpp := Nat.prime_of_mem_primeFactors hpf
  have hqp := Nat.prime_of_mem_primeFactors hqf
  have hm0 : m ≠ 0 := (Nat.mem_primeFactors.mp hpf).2.2
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqp).mpr hne
  have hdvd : p * q ∣ m := hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hpf)
    (Nat.dvd_of_mem_primeFactors hqf)
  have hle : p * q ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
  have h1 : p * q < p * p := by nlinarith [hp2]
  have h2 : q * p < q * q := by nlinarith [hq2]
  have hqltp : q < p := Nat.lt_of_mul_lt_mul_left h1
  have hpltq : p < q := Nat.lt_of_mul_lt_mul_left h2
  omega
