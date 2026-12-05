import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R3
import Mathlib

/-!
A unitary perfect `n` has at most `v2(n) + 1` odd prime factors.
The product formula `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` comes from the
imported reduction `Erdos1052.erdos_1052.R2` (`sum_udiv_of_isUnitaryPerfect`, `sum_udiv_eq_prod`).
Each odd prime power `p ^ e` makes `1 + p ^ e` even, so `2 ^ (number of odd prime factors)` divides
`2 * n`, whose 2-adic valuation is `v2(n) + 1`.
The argument follows Adam Carter's `card_odd_primeFactors_le` in `reductions/Erdos1052.erdos_1052.R1.lean`,
which is not in this step's import chain, so its body is adapted here.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R3.H1 := by
  intro n h
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
  have h1 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
    exact hs
  have hev : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hp1⟩ := Finset.mem_erase.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  rw [Nat.factorization_def n Nat.prime_two]
  omega
