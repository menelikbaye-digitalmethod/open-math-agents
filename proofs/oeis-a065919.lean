import OMAStatements.S_oeis_a065919
import Mathlib

open OMA.S_oeis_a065919 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a065919.main) := by
  intro h
  have g := congrArg (coeff 2) ((PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).1 h.symm)
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, a, A059304, Finset.sum_range_succ, Nat.factorial, coeff_X] at g
  norm_num at g
