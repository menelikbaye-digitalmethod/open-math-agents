import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H1.R1
-- Credit: @tsik2011-dev

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro n hn S hS q hq hq2 hqS hcomp
  have hp := Nat.prime_of_mem_primeFactors hq
  have hnosq : ¬ q ^ 2 ∣ n := fun hs => hqS ((hS q).mpr ⟨hp, hq2, hs⟩)
  have heq1 : n.factorization q = 1 := by
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    have hlt := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hnosq
    omega
  have hdvd_mul := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, heq1, pow_one, add_comm 1 q] at hdvd_mul
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hq2
  have hdvd : (q + 1) / 2 ∣ n :=
    (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
      (show 2 * ((q + 1) / 2) ∣ 2 * n by rwa [show 2 * ((q + 1) / 2) = q + 1 by omega])
  have h7 : 7 ≤ q := by
    by_contra hlt
    have hle6 : q ≤ 6 := by omega
    interval_cases q <;> try exact absurd hp (by decide)
    · exact absurd rfl hq2
    · exact hcomp (by decide)
    · exact hcomp (by decide)
  exact ⟨heq1, hdvd, h7⟩
