import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  refine ⟨0, fun n h hi ⟨k, hk, hc⟩ => ?_⟩
  exfalso
  have hn := h.2.ne'
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.2 ⟨Nat.prime_three, (dvd_pow_self 3 two_ne_zero).trans ((hi 3).2 rfl).2.2, hn⟩) (by norm_num) fun r hr h2 h3 => by
    have p := Nat.prime_of_mem_primeFactors hr
    have := p.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
    by_contra
    exact h3 ((hi r).1 ⟨p, h2, (p.pow_dvd_iff_le_factorization hn).2 (by omega)⟩)
  obtain ⟨A, B, C, -, -, F, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
  have d := two_pow_add_one_dvd_of_odd_mul (d := 8 * k) (m := n.factorization 2) (by rwa [Nat.factorization_def n Nat.prime_two, ← mul_assoc])
  simp at hk
  rcases hk with rfl | rfl | rfl | rfl <;> [refine absurd (C 7 ?_ ?_ ?_ _ (B 166081 ?_ ?_ ?_ (.trans (by decide +kernel) d)) _ (A 1483 ?_ ?_ ?_ _ (A 11863 ?_ ?_ ?_ _ (B 166081 ?_ ?_ ?_ (.trans (by decide +kernel) d)) ?_) ?_) ?_ ?_) ?_; refine F 17 ?_ ?_ ?_ _ (A 577 ?_ ?_ ?_ _ (B 6925153 ?_ ?_ ?_ (.trans (by decide +kernel) d)) ?_) ?_; refine absurd (C 23 ?_ ?_ ?_ _ (B 94529 ?_ ?_ ?_ (.trans (by decide +kernel) d)) _ (A 137 ?_ ?_ ?_ _ (B 94529 ?_ ?_ ?_ (.trans (by decide +kernel) d)) ?_) ?_ ?_) ?_; refine F 7 ?_ ?_ ?_ _ (A 43609 ?_ ?_ ?_ _ (B 784961 ?_ ?_ ?_ (.trans (by decide +kernel) d)) ?_) ?_] <;> norm_num
