import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H2_R41

/-! The largest prime factor of a unitary perfect number divides one plus its
power of two or one plus a repeated odd prime power. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨hprime, hdiv, hn0⟩ := Nat.mem_primeFactors.mp hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right hdiv 2
  obtain ⟨r, hr, hd⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hprod
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] using hd
  · refine Or.inr ⟨r, hr, hr2, ?_, hd⟩
    obtain ⟨hrprime, hrdiv, _⟩ := Nat.mem_primeFactors.mp hr
    have hpos := hrprime.factorization_pos_of_dvd hn0 hrdiv
    by_contra hsmall
    have he : n.factorization r = 1 := by omega
    rw [he, pow_one] at hd
    obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
    have hle := hmax r hr
    have hrle := hrprime.two_le
    have hnd : ¬ P ∣ 2 := fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    have heq : 1 + r = 2 * (k + 1) := by omega
    rw [heq] at hd
    have hhalf := (hprime.dvd_mul.mp hd).resolve_left hnd
    have := Nat.le_of_dvd (Nat.succ_pos k) hhalf
    omega
