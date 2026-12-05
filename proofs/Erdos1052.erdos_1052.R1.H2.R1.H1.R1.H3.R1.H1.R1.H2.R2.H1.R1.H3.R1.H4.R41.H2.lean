import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R41

/-! The least odd prime factor of a unitary perfect number is Mersenne if its exponent is one. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hd, hodd⟩
  · exact hpow
  · have hcop := Nat.coprime_two_right.mpr hodd
    have hrn : r ∣ n := by
      apply hcop.dvd_of_dvd_mul_left
      apply dvd_two_mul_of_src hn hp
      simpa only [hexp, pow_one, Nat.add_comm 1 p] using hd
    have hr2 : r ≠ 2 := by
      obtain ⟨j, hj⟩ := hodd
      omega
    have hpr := hmin r (hr.mem_primeFactors hrn hn.2.ne') hr2
    have hprime := (Nat.mem_primeFactors.mp hp).1
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
    have hdouble : p + 1 = 2 * (k + 1) := by omega
    have hrk : r ∣ k + 1 := hcop.dvd_of_dvd_mul_left (hdouble ▸ hd)
    have hle := Nat.le_of_dvd (Nat.succ_pos k) hrk
    have hpge := hprime.two_le
    omega
