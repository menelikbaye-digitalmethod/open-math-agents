import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3_H2_R1_H1_R41

/-! The largest prime factor of a unitary perfect number divides a term of its unitary
divisor product coming from the prime 2 or from a repeated odd prime. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3_H2_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hprime := Nat.prime_of_mem_primeFactors hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hd⟩ := (hprime.prime.dvd_finsetProd_iff
    (fun r => 1 + r ^ n.factorization r)).mp hprod
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] using hd
  right
  refine ⟨r, hr, hr2, ?_, hd⟩
  have hrprime := Nat.prime_of_mem_primeFactors hr
  have he := hrprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
  by_contra hsmall
  have he1 : n.factorization r = 1 := by omega
  rw [he1, pow_one] at hd
  have hbound := hmax r hr
  have hodd := hrprime.eq_two_or_odd.resolve_left hr2
  have hrge := hrprime.two_le
  have hhalf : 1 + r = 2 * ((1 + r) / 2) := by omega
  rw [hhalf] at hd
  rcases hprime.dvd_mul.mp hd with htwo | hdiv
  · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
    omega
  · have := Nat.le_of_dvd (by omega : 0 < (1 + r) / 2) hdiv
    omega
