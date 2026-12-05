import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R3
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R3.H2 := by
  intro p n hp _
  apply Finset.card_le_card_of_injOn (fun r => r + 1)
  · intro r hr
    obtain ⟨_, hdig⟩ := Finset.mem_filter.mp hr
    have hquot := Nat.div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
    rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
    have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
      calc p ^ (r + 1)
          = p ^ r * p := by rw [pow_succ]
        _ ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hdig
        _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
        _ ≤ 2 * (n % (p ^ r * p)) := Nat.mul_le_mul_left 2 hquot
        _ = 2 * (n % p ^ (r + 1)) := by rw [pow_succ]
    have hle : p ^ (r + 1) ≤ 2 * n := hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
    have hlog : r + 1 ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hle
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hlog⟩, hcarry⟩
  · intro a _ b _ hab
    exact Nat.succ.inj hab
