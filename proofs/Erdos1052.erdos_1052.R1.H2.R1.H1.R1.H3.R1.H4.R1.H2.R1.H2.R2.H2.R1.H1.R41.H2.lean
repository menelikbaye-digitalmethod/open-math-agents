import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R41

/-! If the least odd prime factor of a unitary perfect number occurs once, it is a Mersenne prime. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_two_mul_of_src)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  apply (Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1)).resolve_right
  rintro ⟨r, hr, hd, hodd⟩
  have hr2 : r ≠ 2 := by
    obtain ⟨j, hj⟩ := hodd
    omega
  have hcop := cop2 hr hr2
  have hprod : r ∣ 2 * n := dvd_two_mul_of_src hn hp (by
    simpa only [hexp, pow_one, Nat.add_comm] using hd)
  obtain ⟨hpp, _, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hcop.dvd_of_dvd_mul_left hprod, hn0⟩
  have hle := hmin r hrmem hr2
  obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hp2
  rw [show p + 1 = 2 * (k + 1) by omega] at hd
  have hsmall := Nat.le_of_dvd (Nat.succ_pos k) (hcop.dvd_of_dvd_mul_left hd)
  have := hpp.two_le
  omega
