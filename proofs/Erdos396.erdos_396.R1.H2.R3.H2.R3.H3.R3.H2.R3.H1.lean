import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R3
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H2.R3.H1`

For every prime `p`, every `n`, and every `j ≥ 1`, Euclidean division of `n` by `p ^ j` gives
`(2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0`. Summing over
`j ∈ Icc 1 (Nat.log p (2 * n))` yields the exact equality with the Kummer carry-count cardinality.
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

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R3.H1 := by
  intro p n hp
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (carry_indicator (pow_pos hp.pos j)).symm

