import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R3
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H2.R3.H2`

For any prime `p` and `n : ℕ`, each digit index `r ∈ range (Nat.log p n + 1)` with
`p ≤ 2 * ((n / p ^ r) % p)` satisfies `n % p ^ (r + 1) ≥ ((n / p ^ r) % p) * p ^ r`, hence
`p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1))` and `r + 1 ≤ Nat.log p (2 * n)`. Thus `r ↦ r + 1`
injects upper-half base-`p` digits into Kummer carry positions.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R3.H2 := by
  intro p n hp
  apply Finset.card_le_card_of_injOn (fun r => r + 1)
  · intro r hr
    simp only [mem_coe, mem_filter, mem_range, mem_Icc] at hr ⊢
    obtain ⟨hr_lt, hdig⟩ := hr
    have hpow_pos : 0 < p ^ r := pow_pos hp.pos r
    have hrem : (n / p ^ r) % p * p ^ r ≤ n % p ^ (r + 1) := by
      have h1 : (n / p ^ r) % p = (n % (p ^ r * p)) / p ^ r := by
        rw [Nat.mod_mul_right_div_self]
      rw [pow_succ, h1]
      exact Nat.div_mul_le_self (n % (p ^ r * p)) (p ^ r)
    have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
      calc p ^ (r + 1) = p * p ^ r := by rw [pow_succ, mul_comm]
        _ ≤ (2 * ((n / p ^ r) % p)) * p ^ r := Nat.mul_le_mul_right (p ^ r) hdig
        _ = 2 * ((n / p ^ r) % p * p ^ r) := by ring
        _ ≤ 2 * (n % p ^ (r + 1)) := Nat.mul_le_mul_left 2 hrem
    have hle2n : p ^ (r + 1) ≤ 2 * n := hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
    exact ⟨⟨Nat.succ_pos _, Nat.le_log_of_pow_le hp.one_lt hle2n⟩, hcarry⟩
  · intro a _ b _ hab
    exact Nat.succ.inj hab

