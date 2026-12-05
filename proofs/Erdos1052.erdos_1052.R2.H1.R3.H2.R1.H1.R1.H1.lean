import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R1.H1: the odd part of a unitary perfect number
-- 2^a m has at most a + 1 distinct prime factors.

namespace OMA.Helpers

-- Every odd prime of n contributes an even factor 1 + p^a_p, so 2^(number of odd primes)
-- divides the product of these factors.
theorem sw1052_two_pow_dvd (n : ℕ) :
    2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (1 + p ^ n.factorization p) := by
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  obtain ⟨hpf, hp2⟩ := Finset.mem_filter.mp hp
  have hodd : Odd (p ^ n.factorization p) :=
    ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow
  rw [← even_iff_two_dvd, add_comm]
  exact hodd.add_one

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1.H1 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hsub : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (1 + p ^ n.factorization p) ∣
      2 * n := by
    rw [← hsum]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have h := (OMA.Helpers.sw1052_two_pow_dvd n).trans hsub
  have hfac := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp h
  rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hfac
  omega
-- Re-run after the statement or reduction merged upstream.
