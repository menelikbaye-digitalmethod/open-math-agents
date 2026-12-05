import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R4.H1`

For every positive divisor `d = p ^ j`, writing `n = d * (n / d) + (n % d)` with `n % d < d`
shows `(2 * n) / d - 2 * (n / d) = if d ≤ 2 * (n % d) then 1 else 0`. Summing over
`j ∈ Icc 1 (Nat.log p (2 * n))` proves the exact identity with `Finset.card_filter`.
-/

open Finset

private lemma floor_diff_eq_ite (n d : ℕ) (hd : 0 < d) :
    (if d ≤ 2 * (n % d) then 1 else 0) = (2 * n) / d - 2 * (n / d) := by
  have hmod : n % d < d := Nat.mod_lt n hd
  have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
  split_ifs with hle
  · have hsub : d + (2 * (n % d) - d) = 2 * (n % d) := Nat.add_sub_of_le hle
    have h2n : 2 * n = d * (2 * (n / d) + 1) + (2 * (n % d) - d) := by
      calc 2 * n = 2 * (d * (n / d) + n % d) := by rw [← hdiv]
        _ = d * (2 * (n / d)) + 2 * (n % d) := by ring
        _ = d * (2 * (n / d)) + (d + (2 * (n % d) - d)) :=
              congrArg (d * (2 * (n / d)) + ·) hsub.symm
        _ = d * (2 * (n / d) + 1) + (2 * (n % d) - d) := by ring
    have hrem : 2 * (n % d) - d < d := by omega
    have hq : (2 * n) / d = 2 * (n / d) + 1 := by
      rw [h2n, Nat.mul_add_div hd, Nat.div_eq_of_lt hrem, add_zero]
    omega
  · have h2n : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by
      calc 2 * n = 2 * (d * (n / d) + n % d) := by rw [← hdiv]
        _ = d * (2 * (n / d)) + 2 * (n % d) := by ring
    have hrem : 2 * (n % d) < d := by omega
    have hq : (2 * n) / d = 2 * (n / d) := by
      rw [h2n, Nat.mul_add_div hd, Nat.div_eq_of_lt hrem, add_zero]
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4.H1 := by
  intro n p hp
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact floor_diff_eq_ite n (p ^ j) (Nat.pow_pos hp.pos)
