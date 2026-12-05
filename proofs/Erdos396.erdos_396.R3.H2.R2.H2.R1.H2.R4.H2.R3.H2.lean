import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R3
import Mathlib

/-! # Proof of `Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R4.H2.R3.H2` -/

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

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R3.H2 := by
  intro p n i hp hip hin hpdvd
  set q := (n - i) / p
  have hmul : p * q = n - i := Nat.mul_div_cancel' hpdvd
  have hn_eq : n = p * q + i := by omega
  have hq_eq : ∑ j ∈ Icc 1 (Nat.log p (2 * q)), ((2 * q) / p ^ j - 2 * (q / p ^ j)) =
      ((Icc 1 (Nat.log p (2 * q))).filter (fun j => p ^ j ≤ 2 * (q % p ^ j))).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ => carry_indicator (pow_pos hp.pos j)
  have hn_card : ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) =
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ => carry_indicator (pow_pos hp.pos j)
  dsimp only
  rw [hq_eq, hn_card]
  apply Finset.card_le_card_of_injOn (fun j => j + 1)
  · intro j hj
    obtain ⟨_, hcarry_q⟩ := mem_filter.mp hj
    have hmod_n : n % p ^ (j + 1) = p * (q % p ^ j) + i := by
      have hdiv_q : q = p ^ j * (q / p ^ j) + q % p ^ j := (Nat.div_add_mod q (p ^ j)).symm
      have hn_split : n = p ^ (j + 1) * (q / p ^ j) + (p * (q % p ^ j) + i) := by
        calc n = p * q + i := hn_eq
          _ = p * (p ^ j * (q / p ^ j) + q % p ^ j) + i := by rw [← hdiv_q]
          _ = p ^ (j + 1) * (q / p ^ j) + (p * (q % p ^ j) + i) := by rw [pow_succ']; ring
      have hlt : p * (q % p ^ j) + i < p ^ (j + 1) := by
        have hqlt : q % p ^ j < p ^ j := Nat.mod_lt q (pow_pos hp.pos j)
        have h1 : p * (q % p ^ j) + p ≤ p * p ^ j := by
          calc p * (q % p ^ j) + p = p * (q % p ^ j + 1) := by ring
            _ ≤ p * p ^ j := Nat.mul_le_mul_left p hqlt
        rw [pow_succ']; omega
      rw [hn_split, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hcarry_n : p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) := by
      rw [hmod_n]
      calc p ^ (j + 1) = p * p ^ j := by rw [pow_succ']
        _ ≤ p * (2 * (q % p ^ j)) := Nat.mul_le_mul_left p hcarry_q
        _ = 2 * (p * (q % p ^ j)) := by ring
        _ ≤ 2 * (p * (q % p ^ j) + i) := by omega
    have hle : p ^ (j + 1) ≤ 2 * n := hcarry_n.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
    have hlog : j + 1 ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hle
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos j, hlog⟩, hcarry_n⟩
  · intro a _ b _ hab
    exact Nat.succ.inj hab
