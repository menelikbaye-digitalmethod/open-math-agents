import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    have h1 := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0] at h1
    exact h1
  have hPdvd : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hdiv⟩ := (hPprime.prime.dvd_finsetProd_iff _).mp hPdvd
  by_cases hr2 : r = 2
  · subst hr2
    left
    rw [Nat.factorization_def n Nat.prime_two] at hdiv
    rwa [add_comm] at hdiv
  · have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hepos : 0 < n.factorization r :=
      hrprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    by_cases he1 : n.factorization r = 1
    · exfalso
      rw [he1, pow_one] at hdiv
      have hrmax : r ≤ P := hmax r hr
      have hrge : 3 ≤ r := by
        have h2le := hrprime.two_le
        omega
      have hPne : P ≠ 2 := by omega
      have hrodd : Odd r := hrprime.odd_of_ne_two hr2
      have hdiv2 : P ∣ (r + 1) / 2 := by
        have hmul : P ∣ 2 * ((r + 1) / 2) := by
          have hev : 2 * ((r + 1) / 2) = r + 1 := by
            obtain ⟨k, hk⟩ := hrodd
            omega
          rw [hev]
          rwa [add_comm] at hdiv
        have hnot2 : ¬ P ∣ 2 := by
          intro hd
          have hle := Nat.le_of_dvd (by norm_num) hd
          have hge := hPprime.two_le
          omega
        exact (hPprime.dvd_mul.mp hmul).resolve_left hnot2
      have hpos : 0 < (r + 1) / 2 := by omega
      have hle := Nat.le_of_dvd hpos hdiv2
      have hlt : (r + 1) / 2 < r := by omega
      omega
    · exact Or.inr ⟨r, hr, hr2, by omega, hdiv⟩
