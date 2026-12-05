import OMAStatements.S_oeis_a341254
import Mathlib

/-!
# Proof of OEIS-A341254 conjecture

Credit: @AkiRA-COM-FP
-/

open OMA.S_oeis_a341254

theorem OMA.solution : type_of% @OMA.S_oeis_a341254.main := by
  intro n hn
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hs := Real.sqrt_nonneg 5
  have hr : r ^ 2 = 2 * r + 1 / 4 := by unfold r; nlinarith
  have hr2 : 2 < r ∧ r < 9 / 4 := by unfold r; constructor <;> nlinarith
  have hrirr : Irrational r := by
    unfold r
    simpa using ((by norm_num : Irrational √5).natCast_add 2).div_natCast (m := 2) (by decide)
  set m := ⌊r * n⌋
  have e0 : (m : ℝ) < r * n :=
    (Int.floor_le _).lt_of_ne ((hrirr.mul_natCast (by omega : n ≠ 0)).ne_int m).symm
  have e1 := Int.lt_floor_add_one (r * n)
  have key : r * m = 2 * m + n / 4 - (r - 2) * (r * n - m) := by linear_combination (n : ℝ) * hr
  have d0 : 0 < (r - 2) * (r * n - m) := mul_pos (by linarith) (by linarith)
  have d1 : (r - 2) * (r * n - m) < 1 / 4 := by nlinarith
  have a0 := Int.floor_le (r * m)
  have a1 := Int.lt_floor_add_one (r * m)
  have i1 : 4 * a n + 1 ≤ 8 * m + n := by
    have : (4 * a n : ℝ) < 8 * m + n := by unfold a; linarith
    exact_mod_cast this
  have i2 : 8 * m + n ≤ 4 * a n + 4 := by
    have : (8 * m + n : ℝ) < 4 * a n + 5 := by unfold a; linarith
    have : 8 * m + n < 4 * a n + 5 := by exact_mod_cast this
    omega
  have j1 : (4 * a n + 1 : ℝ) ≤ 8 * m + n := by exact_mod_cast i1
  have j2 : (8 * m + n : ℝ) ≤ 4 * a n + 4 := by exact_mod_cast i2
  have hn2 : (n : ℝ) * r ^ 2 = 2 * (r * n) + n / 4 := by rw [hr]; ring
  constructor <;> linarith
