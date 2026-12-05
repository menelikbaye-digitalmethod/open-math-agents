import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3_H1_R41

/-! The smallest odd prime factor of a unitary perfect number is a Mersenne prime
if its exponent is one. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  have hbalance : p + 1 ∣ 2 * n := by
    simpa only [hexp, pow_one, Nat.add_comm 1 p] using
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3.Erdos1052Supply.component_dvd_balance hn hp
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hd, hodd⟩
  · exact hpow
  · exfalso
    have hcop := hodd.coprime_two_right
    have hrn : r ∣ n := hcop.dvd_of_dvd_mul_left (hd.trans hbalance)
    have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact hodd.not_two_dvd_nat dvd_rfl
    have hle := hmin r hrmem hr2
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hprime.eq_two_or_odd'.resolve_left hp2
    have heven : p + 1 = 2 * (k + 1) := by omega
    rw [heven] at hd
    have hhalf : r ∣ k + 1 := hcop.dvd_of_dvd_mul_left hd
    have := Nat.le_of_dvd (Nat.succ_pos k) hhalf
    have := hprime.two_le
    omega
