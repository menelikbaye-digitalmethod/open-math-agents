import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H1_R41

/-! The least odd prime factor of a unitary perfect number is a Mersenne prime if its exponent is one. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hsucc : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    simpa only [hfac, pow_one, Nat.add_comm 1 p] using
      Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hd, hodd⟩
  · exact hpow
  · have hr2 : r ≠ 2 := by
      rintro rfl
      norm_num at hodd
    have hrn : r ∣ n := (hr.dvd_mul.mp (hd.trans hsucc)).resolve_left
      (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
    have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr2
    have hbound := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hr hr2
      (Nat.prime_of_mem_primeFactors hp) hp2 hd
    have := hr.two_le
    omega
