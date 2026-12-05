import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R41

/-! If the smallest odd prime factor of a unitary perfect number occurs once,
then its successor is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  have hd := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, hexp, pow_one, add_comm 1 p] at hd
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
  intro r hr hdiv
  by_contra hr2
  have hnot := mt (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2
  have hrn := (hr.dvd_mul.mp (hdiv.trans hd)).resolve_left hnot
  have := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr2
  obtain ⟨k, hk⟩ := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
  rw [show p + 1 = 2 * (k + 1) by omega] at hdiv
  have := Nat.le_of_dvd (Nat.succ_pos k) ((hr.dvd_mul.mp hdiv).resolve_left hnot)
  have := hr.two_le
  omega
