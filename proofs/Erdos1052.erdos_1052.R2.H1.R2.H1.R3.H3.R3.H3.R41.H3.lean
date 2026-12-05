import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R3_H3_R41

/-! The largest prime factor of a unitary perfect number divides a term of its
unitary divisor product coming from either 2 or a repeated odd prime. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R3_H3_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hprod
  have hprime := Nat.prime_of_mem_primeFactors hP
  have hd : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
  by_cases hr2 : r = 2
  · subst r
    exact Or.inl (by simpa [Nat.factorization_def n Nat.prime_two, add_comm] using hdiv)
  · refine Or.inr ⟨r, hr, hr2, ?_, hdiv⟩
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hpos := hrprime.factorization_pos_of_dvd hnpos.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hsmall
    have hone : n.factorization r = 1 := by omega
    rw [hone, pow_one] at hdiv
    obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
    have hrle := hmax r hr
    have hrge := hrprime.two_le
    rw [show 1 + r = 2 * (k + 1) by omega] at hdiv
    rcases hprime.dvd_mul.mp hdiv with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have := Nat.le_of_dvd (Nat.succ_pos k) h
      omega
