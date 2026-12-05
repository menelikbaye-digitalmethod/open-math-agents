import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H2_R3
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H2_R3.H3 := by
  intro n hn hprod
  have h1 : (2 : ℕ) ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hp2).pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have h2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have h3 : (2 : ℕ) ^ (n.primeFactors.erase 2).card ∣ 2 * n := dvd_trans h1 h2
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (by omega)] at h3
  have h4 : (2 * n).factorization 2 = 1 + n.factorization 2 := by
    rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.prime_two.factorization_self]
  omega
