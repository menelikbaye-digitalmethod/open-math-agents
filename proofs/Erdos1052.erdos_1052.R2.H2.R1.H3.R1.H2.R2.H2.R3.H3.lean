import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R2.H2.R3.H3
-- Shorter proof of the identical statement: port of the merged proof of Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R3.H3.R3.H3 on main.
-- Submitted by @McCune1 (LeanSolver). Original author credit stays with that proof.

import Mathlib


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H2_R3.H3 := by
  intro n ha heq
  have hn : n ≠ 0 := by
    rintro rfl
    simp at ha
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn).mpr ha, hn⟩
  have hdvd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  rw [add_comm] at hdvd
  have hodd : Nat.Coprime (2 ^ n.factorization 2 + 1) 2 := by
    rw [Nat.coprime_two_right]
    exact Even.add_one (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  have hdvdn : 2 ^ n.factorization 2 + 1 ∣ n := hodd.dvd_of_dvd_mul_left hdvd
  obtain ⟨m, hm⟩ := Nat.ordProj_dvd n 2
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ n.factorization 2) := by
    rw [Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  rw [Nat.div_eq_of_eq_mul_left (by positivity) (hm.trans (mul_comm _ _))]
  exact hcop.dvd_of_dvd_mul_left (hdvdn.trans (dvd_of_eq hm))
