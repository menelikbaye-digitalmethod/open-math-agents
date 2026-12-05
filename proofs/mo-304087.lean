import OMAStatements.S_mo_304087
import Mathlib

open OMA.S_mo_304087

theorem OMA.gb_zero (t : ℚ) : gbinom t 0 = 1 := by
  simp [gbinom]

theorem OMA.gb_succ (t : ℚ) (k : ℕ) : gbinom t (k + 1) = gbinom t k * (t - k) / (k + 1) := by
  unfold gbinom
  rw [descPochhammer_succ_right, Polynomial.eval_mul, Nat.factorial_succ]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (k.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem OMA.gb1 (t : ℚ) : gbinom t 1 = t := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, OMA.gb_succ, OMA.gb_zero]
  push_cast
  ring

theorem OMA.gb2 (t : ℚ) : gbinom t 2 = t * (t - 1) / 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, OMA.gb_succ, OMA.gb1]
  push_cast
  ring

theorem OMA.gb3 (t : ℚ) : gbinom t 3 = t * (t - 1) * (t - 2) / 6 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, OMA.gb_succ, OMA.gb2]
  push_cast
  ring

theorem OMA.gb4 (t : ℚ) : gbinom t 4 = t * (t - 1) * (t - 2) * (t - 3) / 24 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, OMA.gb_succ, OMA.gb3]
  push_cast
  ring

theorem OMA.gb5 (t : ℚ) : gbinom t 5 = t * (t - 1) * (t - 2) * (t - 3) * (t - 4) / 120 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, OMA.gb_succ, OMA.gb4]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_304087.main := by
  intro n hn x y z hxy
  have hy : y = -1 - x := by linarith
  subst hy
  interval_cases n <;>
    (simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.reduceSub,
      Nat.reduceAdd, OMA.gb_zero, OMA.gb1, OMA.gb2, OMA.gb3, OMA.gb4, OMA.gb5]
     try ring)
