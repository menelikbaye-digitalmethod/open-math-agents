import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R2
import Mathlib
-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2.H2.R2
-- Credit: @weed1231
-- Uses the product formula ucnt1052_formula from the merged reduction Erdos1052.erdos_1052.R3.H2.R2 (credit Salofe).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R2.H1 := by
  intro n hn
  have hf := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have key : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      n.factorization 2 + 1 := by
    rw [hf, Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self]
    ring
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply] at key
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.add_sum_erase _ _ h2] at key
    have hpos : 0 < n.factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2)
    have h0 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
      rw [hk, pow_succ]
      omega
    omega
  · rw [Finset.erase_eq_self.mpr h2]
    omega
