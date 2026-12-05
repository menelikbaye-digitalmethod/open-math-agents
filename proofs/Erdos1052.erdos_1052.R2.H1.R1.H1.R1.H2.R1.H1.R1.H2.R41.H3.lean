import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  have hPprime := Nat.prime_of_mem_primeFactors hP
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hPdvd : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hsum]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hdvd⟩ := (hPprime.prime.dvd_finsetProd_iff _).mp hPdvd
  by_cases hr2 : r = 2
  · left
    subst hr2
    rw [Nat.factorization_def n Nat.prime_two] at hdvd
    rwa [add_comm] at hdvd
  · right
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hepos : 0 < n.factorization r :=
      hrprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    refine ⟨r, hr, hr2, ?_, hdvd⟩
    by_contra hge
    rw [show n.factorization r = 1 by omega, pow_one] at hdvd
    rcases (hmax r hr).eq_or_lt with hreq | hrlt
    · subst hreq
      exact hPprime.not_dvd_one ((Nat.dvd_add_iff_left dvd_rfl).mpr hdvd)
    · have hP2 : P ≠ 2 := by
        have := hrprime.two_le
        omega
      obtain ⟨i, hi⟩ := hPprime.odd_of_ne_two hP2
      obtain ⟨j, hj⟩ := hrprime.odd_of_ne_two hr2
      have hle : P ≤ 1 + r := Nat.le_of_dvd (by omega) hdvd
      omega
