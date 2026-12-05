import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R4
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R4.H3 := by
  intro p n hp ⟨r, hr⟩
  have hquot := Nat.div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    calc p ^ (r + 1)
        = p ^ r * p := by rw [pow_succ]
      _ ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hr
      _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (n % (p ^ r * p)) := Nat.mul_le_mul_left 2 hquot
      _ = 2 * (n % p ^ (r + 1)) := by rw [pow_succ]
  have hle_nn : p ^ (r + 1) ≤ n + n := by
    have := Nat.mod_le n (p ^ (r + 1))
    omega
  have hlog : r + 1 ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hle_nn
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
  exact Finset.card_pos.mpr ⟨r + 1, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨Nat.succ_pos _, Nat.lt_succ_of_le hlog⟩, by omega⟩⟩
