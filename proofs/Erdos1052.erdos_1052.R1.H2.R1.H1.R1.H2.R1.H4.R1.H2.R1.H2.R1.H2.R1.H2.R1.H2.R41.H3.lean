import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R41

/-!
Proof that the largest prime factor of a unitary perfect number divides
one plus the exact power of two, or one plus a repeated odd prime power.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  have hn0 : n ≠ 0 := hn.2.ne'
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPdvd : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  have hd : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    exact hPdvd.mul_left 2
  obtain ⟨r, hr, hdiv⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hd
  by_cases hr2 : r = 2
  · left
    subst hr2
    rw [Nat.factorization_def n Nat.prime_two, add_comm] at hdiv
    exact hdiv
  · right
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrle : r ≤ P := hmax r hr
    have hepos : 0 < n.factorization r :=
      hrprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have he2 : 2 ≤ n.factorization r := by
      by_contra hlt
      have he1 : n.factorization r = 1 := by omega
      rw [he1, pow_one] at hdiv
      have hP2 : P ≠ 2 := by
        intro h
        have hrge : 2 ≤ r := hrprime.two_le
        omega
      have hrodd : Odd r := hrprime.odd_of_ne_two hr2
      have hdiv2 : P ∣ (1 + r) / 2 := by
        obtain ⟨k, hk⟩ : Even (1 + r) := by
          obtain ⟨a, ha⟩ := hrodd
          refine ⟨a + 1, by omega⟩
        have hk2 : (1 + r) / 2 = k := by omega
        rw [hk2]
        have h2k : P ∣ 2 * k := by
          have h := hdiv
          rw [hk] at h
          have hkk : k + k = 2 * k := by ring
          rwa [hkk] at h
        rcases (hPprime.dvd_mul).mp h2k with h | h
        · have hle2 : P ≤ 2 := Nat.le_of_dvd (by norm_num) h
          have hge2 : 2 ≤ P := hPprime.two_le
          omega
        · exact h
      have hpos : 0 < (1 + r) / 2 := by
        have hrge : 2 ≤ r := hrprime.two_le
        omega
      have hle := Nat.le_of_dvd hpos hdiv2
      have hPge : 2 ≤ P := hPprime.two_le
      omega
    exact ⟨r, hr, hr2, he2, hdiv⟩
