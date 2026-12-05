import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R3

/-! The exponent of two in the unitary divisor sum bounds the two prime counts. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R3.H3 := by
  intro n hn
  obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hprod
  have htotal := congrArg (fun m : ℕ => m.factorization 2) hprod
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm 1] at htotal
  apply le_trans _ htotal.le
  rw [← Finset.filter_ne', Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  by_cases htwo : p = 2
  · simp [htwo]
  by_cases hextra : p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3
  · rw [if_pos hextra, if_pos htwo, hextra.2.1, pow_one]
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp
    change 4 ∣ 1 + p
    have := hextra.2.2
    omega
  · rw [if_neg hextra, if_pos htwo, zero_add]
    apply (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp
    rw [add_comm, ← even_iff_two_dvd]
    exact (((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two htwo).pow).add_one
