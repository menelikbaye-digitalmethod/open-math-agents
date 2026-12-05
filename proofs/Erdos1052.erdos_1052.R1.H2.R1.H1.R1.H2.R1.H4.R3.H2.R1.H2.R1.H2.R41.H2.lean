import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H2_R1_H2_R41

/-! The smallest odd prime factor of a unitary perfect number is a Mersenne prime
when its exponent is one. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H2_R1_H2_R41.H2 := by
  intro n p hn hp hp₂ hmin hexp
  have hprod := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, hexp, pow_one, Nat.add_comm 1 p] at hprod
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hd, hodd⟩
  · exact hpow
  · obtain ⟨j, hj⟩ := hodd
    have hr₂ : r ≠ 2 := by omega
    have hnd : ¬ r ∣ 2 := fun h => hr₂ ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    have hrn : r ∣ n := (hr.dvd_mul.mp (hd.trans hprod)).resolve_left hnd
    have hle := hmin r (hr.mem_primeFactors hrn (Nat.mem_primeFactors.mp hp).2.2) hr₂
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp₂
    rw [show p + 1 = 2 * (k + 1) by omega] at hd
    have hrk : r ∣ k + 1 := (hr.dvd_mul.mp hd).resolve_left hnd
    have := Nat.le_of_dvd (Nat.succ_pos k) hrk
    have := hprime.two_le
    omega
