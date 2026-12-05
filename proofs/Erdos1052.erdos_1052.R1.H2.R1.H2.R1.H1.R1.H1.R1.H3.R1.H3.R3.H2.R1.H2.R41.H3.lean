import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3_H2_R1_H2_R41

/-! The largest prime factor of a unitary perfect number divides one plus its exact
power of two or one plus a repeated odd prime power. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3_H2_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨hprime, hdiv, hn0⟩ := Nat.mem_primeFactors.mp hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right hdiv 2
  obtain ⟨r, hr, hd⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hprod
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hd
  · right
    refine ⟨r, hr, hr2, ?_, hd⟩
    obtain ⟨hrprime, hrdiv, _⟩ := Nat.mem_primeFactors.mp hr
    have he := hrprime.factorization_pos_of_dvd hn0 hrdiv
    by_contra hsmall
    have he1 : n.factorization r = 1 := by omega
    rw [he1, pow_one] at hd
    obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
    have hrle := hmax r hr
    have hrlb := hrprime.two_le
    have heven : 1 + r = 2 * (k + 1) := by omega
    rw [heven] at hd
    rcases hprime.dvd_mul.mp hd with htwo | hhalf
    · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
      omega
    · have := Nat.le_of_dvd (Nat.succ_pos k) hhalf
      omega
