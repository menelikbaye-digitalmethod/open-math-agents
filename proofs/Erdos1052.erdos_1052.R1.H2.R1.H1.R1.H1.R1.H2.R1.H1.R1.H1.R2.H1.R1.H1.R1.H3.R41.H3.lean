import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H3_R41

/-! For an odd prime factor `r`, the largest prime factor exceeds both factors
of `1 + r = 2 * ((r + 1) / 2)`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H3_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨hPprime, hPn, hn0⟩ := Nat.mem_primeFactors.mp hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right hPn 2
  obtain ⟨r, hr, hd⟩ := (hPprime.prime.dvd_finsetProd_iff _).mp hprod
  by_cases hr2 : r = 2
  · subst r
    exact Or.inl (by simpa only [Nat.factorization_def n Nat.prime_two, add_comm] using hd)
  · refine Or.inr ⟨r, hr, hr2, ?_, hd⟩
    obtain ⟨hrprime, hrn, _⟩ := Nat.mem_primeFactors.mp hr
    have he := hrprime.factorization_pos_of_dvd hn0 hrn
    by_contra hsmall
    have he1 : n.factorization r = 1 := by omega
    obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
    have hsum : 1 + r = 2 * (k + 1) := by omega
    rw [he1, pow_one, hsum] at hd
    have hrle := hmax r hr
    have hrge := hrprime.two_le
    rcases hPprime.dvd_mul.mp hd with htwo | hhalf
    · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
      omega
    · have := Nat.le_of_dvd (Nat.succ_pos k) hhalf
      omega
