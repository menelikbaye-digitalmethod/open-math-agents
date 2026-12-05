import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R3.H3 := by
  intro n hn h
  have h1 : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp' := Finset.mem_erase.mp hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp'.2
    have hodd : Odd p := hpp.odd_of_ne_two hp'.1
    have h2 : Odd (p ^ n.factorization p) := hodd.pow
    exact even_iff_two_dvd.mp (odd_one.add_odd h2)
  have h2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have h3 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := h ▸ h1.trans h2
  have h4 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : 2 * n ≠ 0)).mp h3
  rw [Nat.factorization_mul (by norm_num) (by omega)] at h4
  simpa [Nat.Prime.factorization_self Nat.prime_two, add_comm] using h4
