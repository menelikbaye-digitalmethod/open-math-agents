import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H4_R1_H3_R41

/-! If the least odd prime factor of a unitary perfect number occurs once,
its successor is a power of two. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H4_R1_H3_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hd, hodd⟩
  · exact hpow
  · obtain ⟨j, hj⟩ := hodd
    have hr2 : r ≠ 2 := by omega
    have hrn : r ∣ n := by
      apply dvd_of_dvd_two_mul (cop2 hr hr2)
      apply dvd_two_mul_of_src hn hp
      simpa only [hfac, pow_one, Nat.add_comm 1 p] using hd
    obtain ⟨hpPrime, _, hn0⟩ := Nat.mem_primeFactors.mp hp
    have hpr := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩) hr2
    obtain ⟨k, hk⟩ := hpPrime.odd_of_ne_two hp2
    have hhalf : r ∣ k + 1 := by
      apply dvd_of_dvd_two_mul (cop2 hr hr2)
      rwa [show 2 * (k + 1) = p + 1 by omega]
    have hrle := Nat.le_of_dvd (Nat.succ_pos k) hhalf
    have hpge := hpPrime.two_le
    omega
