import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R41

/-! If the smallest odd prime factor of a unitary perfect number occurs once,
then its successor is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R41.H2 := by
  intro n p hn hp hp₂ hmin hexp
  have hd : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at h
    simpa only [hexp, pow_one, Nat.add_comm 1 p] using h
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hrd, hodd⟩
  · exact hpow
  · obtain ⟨j, hj⟩ := hodd
    have hr₂ : r ≠ 2 := by omega
    have hnd : ¬ r ∣ 2 := fun h => hr₂ (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hr.ne_one)
    have hrn := (hr.dvd_mul.mp (hrd.trans hd)).resolve_left hnd
    obtain ⟨hpprime, _, hn₀⟩ := Nat.mem_primeFactors.mp hp
    have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn₀⟩) hr₂
    obtain ⟨k, hk⟩ := hpprime.eq_two_or_odd'.resolve_left hp₂
    have heq : p + 1 = 2 * (k + 1) := by omega
    rw [heq] at hrd
    have hrle := Nat.le_of_dvd (Nat.succ_pos k) ((hr.dvd_mul.mp hrd).resolve_left hnd)
    have := hpprime.two_le
    omega
