import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R3
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R3.H1 := by
  intro p n hp
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have h2n : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by
    calc 2 * n
        = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [Nat.div_add_mod]
      _ = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by ring
  have hquot : (2 * n) / p ^ j = 2 * (n / p ^ j) + (2 * (n % p ^ j)) / p ^ j := by
    rw [h2n, Nat.mul_add_div hq]
  have hrem : n % p ^ j < p ^ j := Nat.mod_lt n hq
  rw [hquot]
  split_ifs with h
  · have hge1 : 1 ≤ (2 * (n % p ^ j)) / p ^ j := Nat.div_pos h hq
    have hlt2 : (2 * (n % p ^ j)) / p ^ j < 2 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    omega
  · have h0 : (2 * (n % p ^ j)) / p ^ j = 0 := Nat.div_eq_of_lt (by omega)
    omega
