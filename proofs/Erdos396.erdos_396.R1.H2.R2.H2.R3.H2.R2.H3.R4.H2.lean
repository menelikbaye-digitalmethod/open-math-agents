import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R4
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R2.H3.R4.H2`

Each upper-half base-`p` digit `r ∈ range (Nat.log p n + 1)` with `p ≤ 2 * ((n / p ^ r) % p)`
injects via `r ↦ r + 1` into a carry position `j ∈ Icc 1 (Nat.log p (2 * n))` with
`p ^ j ≤ 2 * (n % p ^ j)`, and every such position contributes `1` to the Legendre
quotient-difference sum `∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))`.
-/

open Finset

private lemma carry_indicator {d n : ℕ} (hd : 0 < d) :
    (2 * n) / d - 2 * (n / d) = if d ≤ 2 * (n % d) then 1 else 0 := by
  have hmod : n % d < d := Nat.mod_lt n hd
  have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
  split_ifs with h
  · have hmul : d * (2 * (n / d) + 1) = 2 * (d * (n / d)) + d := by ring
    have h2 : 2 * n = d * (2 * (n / d) + 1) + (2 * (n % d) - d) := by omega
    have hlt : 2 * (n % d) - d < d := by omega
    have hq : (2 * n) / d = 2 * (n / d) + 1 := by
      rw [h2, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, add_zero]
    omega
  · have hmul : d * (2 * (n / d)) = 2 * (d * (n / d)) := by ring
    have h2 : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by omega
    have hlt : 2 * (n % d) < d := by omega
    have hq : (2 * n) / d = 2 * (n / d) := by
      rw [h2, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, add_zero]
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R4.H2 := by
  intro p n hp
  have hcard_eq :
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card =
      ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ => (carry_indicator (pow_pos hp.pos j)).symm
  rw [← hcard_eq]
  apply Finset.card_le_card_of_injOn (fun r => r + 1)
  · intro r hr
    obtain ⟨_, hdig⟩ := mem_filter.mp hr
    have hquot := Nat.div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
    rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
    have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
      calc p ^ (r + 1) = p ^ r * p := by rw [pow_succ]
        _ ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hdig
        _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
        _ ≤ 2 * (n % (p ^ r * p)) := Nat.mul_le_mul_left 2 hquot
        _ = 2 * (n % p ^ (r + 1)) := by rw [pow_succ]
    have hle : p ^ (r + 1) ≤ 2 * n := hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
    have hlog : r + 1 ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hle
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos r, hlog⟩, hcarry⟩
  · intro a _ b _ hab
    exact Nat.succ.inj hab

