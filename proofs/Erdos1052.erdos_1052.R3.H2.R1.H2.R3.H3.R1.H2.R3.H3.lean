import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R3.H3 := by
  intro n hn hprod
  have hdiv : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← Finset.prod_const, ← hprod]
    refine dvd_trans (Finset.prod_dvd_prod_of_dvd (fun _ => 2)
      (fun p => 1 + p ^ n.factorization p) ?_)
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
    intro p hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hodd : Odd p := hpp.odd_of_ne_two hp2
    have hpow : Odd (p ^ n.factorization p) := hodd.pow
    show 2 ∣ 1 + p ^ n.factorization p
    rw [← even_iff_two_dvd, add_comm]
    exact hpow.add_one
  have h2n : 2 * n ≠ 0 := by omega
  rw [Nat.prime_two.pow_dvd_iff_le_factorization h2n] at hdiv
  rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hdiv
  omega
