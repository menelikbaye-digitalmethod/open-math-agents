import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41

/-! The largest prime factor of a unitary perfect number divides a factor of its
unitary divisor sum coming from a power of two or a repeated odd prime. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41.H3 := by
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
    exact Or.inl (by simpa [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hdiv)
  · refine Or.inr ⟨r, hr, hr2, ?_, hdiv⟩
    obtain ⟨hrprime, hrdvd, hn0⟩ := Nat.mem_primeFactors.mp hr
    have hpos := hrprime.factorization_pos_of_dvd hn0 hrdvd
    by_contra hsmall
    have he : n.factorization r = 1 := by omega
    rw [he, pow_one] at hdiv
    obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
    have hdouble : 1 + r = 2 * (k + 1) := by omega
    rw [hdouble] at hdiv
    have hrle := hmax r hr
    have hrge := hrprime.two_le
    rcases hprime.dvd_mul.mp hdiv with htwo | hhalf
    · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
      omega
    · have := Nat.le_of_dvd (Nat.succ_pos k) hhalf
      omega
