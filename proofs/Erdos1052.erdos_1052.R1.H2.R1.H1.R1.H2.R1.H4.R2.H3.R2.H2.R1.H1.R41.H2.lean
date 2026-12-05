import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H1_R41

/-! If the smallest odd prime factor of a unitary perfect number occurs once,
then adding one to that prime gives a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hpow
  obtain ⟨hpPrime, _, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hfactor : p + 1 ∣ 2 * n := by
    have hd := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn] at hd
    simpa only [hpow, pow_one, Nat.add_comm 1 p] using hd
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with h | ⟨r, hr, hd, j, hj⟩
  · exact h
  · have hr2 : r ≠ 2 := by omega
    have hrnd : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    have hrn : r ∣ n := (hr.dvd_mul.mp (hd.trans hfactor)).resolve_left hrnd
    have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩) hr2
    obtain ⟨k, hk⟩ := hpPrime.eq_two_or_odd'.resolve_left hp2
    have he : p + 1 = 2 * (k + 1) := by omega
    rw [he] at hd
    have hhalf := (hr.dvd_mul.mp hd).resolve_left hrnd
    have hbound := Nat.le_of_dvd (Nat.succ_pos k) hhalf
    have hpge := hpPrime.two_le
    omega
