import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R2
-- Credit: @mfmiami

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2.H2 := by
  intro n h ha3
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0]
    exact (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h).2
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have hsplit : (1 + 2 ^ n.factorization 2) * ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q) = 2 * n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun q => 1 + q ^ n.factorization q) h2mem]
    exact hprod
  have hpow9 : 9 ≤ 2 ^ n.factorization 2 + 1 := by
    have h8 : 2 ^ 3 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by decide) ha3
    omega
  have hp_ne2 : ∀ p ∈ (2 ^ n.factorization 2 + 1).primeFactors, p ≠ 2 := by
    intro p hp h2
    subst h2
    have hd : 2 ∣ 2 ^ n.factorization 2 + 1 := Nat.dvd_of_mem_primeFactors hp
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp hd
    omega
  have hsub : (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := hp_ne2 p hp
    have hpd : p ∣ 2 ^ n.factorization 2 + 1 := Nat.dvd_of_mem_primeFactors hp
    have hpd2n : p ∣ 2 * n := by
      rw [← hsplit, add_comm]
      exact dvd_mul_of_dvd_left hpd _
    have hcop : Nat.Coprime p 2 :=
      (hpp.coprime_iff_not_dvd.mpr fun h2 => hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2))
    have hpn : p ∣ n := hcop.dvd_of_dvd_mul_left hpd2n
    exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn0⟩⟩
  refine ⟨hsub, hpow9, ?_⟩
  intro p hp hpQ
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := hp_ne2 p hp
  have hpd : p ∣ 1 + 2 ^ n.factorization 2 := by
    rw [add_comm]
    exact Nat.dvd_of_mem_primeFactors hp
  have hp2_2n : p ^ 2 ∣ 2 * n := by
    rw [sq, ← hsplit]
    exact mul_dvd_mul hpd hpQ
  have hcop : Nat.Coprime (p ^ 2) 2 :=
    (hpp.coprime_iff_not_dvd.mpr fun h2 => hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2)).pow_left 2
  exact hcop.dvd_of_dvd_mul_left hp2_2n
