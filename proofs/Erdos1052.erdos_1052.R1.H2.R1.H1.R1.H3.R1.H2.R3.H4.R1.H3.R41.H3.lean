import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H4_R1_H3_R41

/-! The largest prime factor of a unitary perfect number divides one of its unitary sum factors. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H4_R1_H3_R41.H3 := by
  intro n P hn hP hmax
  have hprime := Nat.prime_of_mem_primeFactors hP
  have hd : P ∣ 2 * n := (Nat.dvd_of_mem_primeFactors hP).mul_left 2
  rw [← prod_eq_two_mul hn] at hd
  obtain ⟨r, hr, hdiv⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hd
  change P ∣ 1 + r ^ n.factorization r at hdiv
  by_cases hr2 : r = 2
  · subst r
    exact Or.inl (by simpa only [fact2_eq, Nat.add_comm] using hdiv)
  · refine Or.inr ⟨r, hr, hr2, ?_, hdiv⟩
    by_contra hsmall
    have hpos := fact_pos hr
    have hone : n.factorization r = 1 := by omega
    rw [hone, pow_one] at hdiv
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hodd := hrprime.mod_two_eq_one_iff_ne_two.mpr hr2
    have hrbound := hrprime.two_le
    have hle := hmax r hr
    have hP2 : P ≠ 2 := by omega
    have heq : 1 + r = 2 * ((1 + r) / 2) := by omega
    rw [heq] at hdiv
    have hhalf := dvd_of_dvd_two_mul (cop2 hprime hP2) hdiv
    have := Nat.le_of_dvd (by omega : 0 < (1 + r) / 2) hhalf
    omega
