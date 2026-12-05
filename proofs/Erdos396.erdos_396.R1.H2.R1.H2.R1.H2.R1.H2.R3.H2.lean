import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R3
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R3.H2`

Using `n - i = (i + 1) * q_i` (from `i + 1 ∣ 2431 * 18!`), `p ∣ q_i` implies `p ∣ n - i`.
Writing `m = (n - i) / p`, since `i < 18 < 35 ≤ B < p`, we have `n = p * m + i` with `i < p`,
so `n / p = m` and `n / p ^ (r + 1) = m / p ^ r`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R3.H2 := by
  intro B u i p hB hi hp hpB hpdvd
  set M := 2431 * Nat.factorial 18
  set s := B.factorial * (u + 1)
  set n := M * s - 1
  have hs_pos : 0 < s := Nat.mul_pos (Nat.factorial_pos B) (Nat.succ_pos u)
  have hi_dvd_M : i + 1 ∣ M :=
    (Nat.dvd_factorial (Nat.succ_pos i) (by omega)).trans (dvd_mul_left _ 2431)
  have hM_ge : 19 ≤ M := by
    have : 18 ≤ Nat.factorial 18 := Nat.self_le_factorial 18
    dsimp [M]; omega
  have hMs_ge : M ≤ M * s := Nat.le_mul_of_pos_right M hs_pos
  have hq_pos : 1 ≤ M / (i + 1) * s := by
    have h1 : 1 ≤ M / (i + 1) := Nat.div_pos (by omega) (Nat.succ_pos i)
    exact Nat.mul_pos h1 hs_pos
  have hdecomp : n - i = (i + 1) * (M / (i + 1) * s - 1) := by
    have hmul : (i + 1) * (M / (i + 1)) = M := Nat.mul_div_cancel' hi_dvd_M
    have h1 : (i + 1) * (M / (i + 1) * s) = M * s := by rw [← Nat.mul_assoc, hmul]
    have h2 : (i + 1) * (M / (i + 1) * s - 1) + (i + 1) = M * s := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have : i + 1 ≤ (i + 1) * (M / (i + 1) * s) := Nat.le_mul_of_pos_right _ hq_pos
      omega
    dsimp [n]; omega
  have hpni : p ∣ n - i := by
    rw [hdecomp]
    exact dvd_mul_of_dvd_right hpdvd (i + 1)
  refine ⟨hpni, fun r => ?_⟩
  set m := (n - i) / p
  have hpm : p * m = n - i := Nat.mul_div_cancel' hpni
  have hn_eq : n = p * m + i := by dsimp [n] at *; omega
  have hdiv_p : n / p = m := by
    rw [hn_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega : i < p), add_zero]
  have hdiv_pow : n / p ^ (r + 1) = m / p ^ r := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv_p]
  rw [hdiv_pow]

