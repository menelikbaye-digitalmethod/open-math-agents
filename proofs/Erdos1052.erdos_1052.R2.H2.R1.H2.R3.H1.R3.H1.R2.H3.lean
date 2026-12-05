import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R3.H1.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R3.H1.R2
-- Each factor 1 + p^e with p % 3 = 2 and e odd is divisible by 3, so the 3-adic valuation of the
-- product (a sum of valuations of nonzero factors) is at least the number of such p.

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H1_R2.H3 := by
  intro P e
  classical
  have hd (p : ℕ) (h : p % 3 = 2 ∧ Odd (e p)) : 3 ∣ 1 + p ^ e p := by
    obtain ⟨hp, k, hk⟩ := h
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod p, hp, hk, pow_succ, Nat.mul_mod, pow_mul,
      Nat.pow_mod (a := 2 ^ 2)]
    norm_num
  rw [Nat.factorization_prod (fun p hp => by positivity), Finsupp.finsetSum_apply]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p hp
  split_ifs with h
  · exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp (hd p h)
  · exact Nat.zero_le _
