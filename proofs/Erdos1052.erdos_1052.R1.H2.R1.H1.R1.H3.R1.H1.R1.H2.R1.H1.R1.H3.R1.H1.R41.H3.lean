import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R41

/-! The largest prime factor of a unitary perfect number divides one plus its power of two
or one plus an odd prime power of exponent at least two. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_of_dvd_two_mul)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨hprime, hPn, hn0⟩ := Nat.mem_primeFactors.mp hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right hPn 2
  obtain ⟨r, hr, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hprod
  by_cases hr2 : r = 2
  · subst r
    exact Or.inl (by simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hdiv)
  · refine Or.inr ⟨r, hr, hr2, ?_, hdiv⟩
    obtain ⟨hrprime, hrn, _⟩ := Nat.mem_primeFactors.mp hr
    have hepos := hrprime.factorization_pos_of_dvd hn0 hrn
    have hrle := hmax r hr
    have hrge := hrprime.two_le
    by_contra hsmall
    have he : n.factorization r = 1 := by omega
    obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
    have hdouble : 1 + r = 2 * (k + 1) := by omega
    rw [he, pow_one, hdouble] at hdiv
    have hhalf := dvd_of_dvd_two_mul (cop2 hprime (by omega)) hdiv
    have hle := Nat.le_of_dvd (Nat.succ_pos k) hhalf
    omega
