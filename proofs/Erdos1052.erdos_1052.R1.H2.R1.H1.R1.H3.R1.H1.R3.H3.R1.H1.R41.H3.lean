import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H1_R41

/-! The largest prime factor of a unitary perfect number divides a term in its
unitary divisor product. For an odd prime `r` occurring once, the odd prime
divisors of `1 + r` are bounded by `(1 + r) / 2 < r`. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hprime := Nat.prime_of_mem_primeFactors hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hd⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hprod
  by_cases hr2 : r = 2
  · subst r
    exact Or.inl (by simpa only [fact2_eq, Nat.add_comm] using hd)
  · refine Or.inr ⟨r, hr, hr2, ?_, hd⟩
    by_contra hsmall
    have hpos := fact_pos hr
    have he : n.factorization r = 1 := by omega
    change P ∣ 1 + r ^ n.factorization r at hd
    rw [he, pow_one] at hd
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hrle := hmax r hr
    have hrge := hrprime.two_le
    have hP2 : P ≠ 2 := by omega
    have hodd := hrprime.eq_two_or_odd.resolve_left hr2
    have hsplit : 1 + r = 2 * ((1 + r) / 2) := by omega
    rw [hsplit] at hd
    have hhalf := (cop2 hprime hP2).dvd_of_dvd_mul_left hd
    have hle := Nat.le_of_dvd (show 0 < (1 + r) / 2 by omega) hhalf
    omega
