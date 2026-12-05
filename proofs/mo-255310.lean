import OMAStatements.S_mo_255310
import Mathlib

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_255310.main := by
  rw [sub_mul, sub_mul, one_mul, pow_two, mul_assoc]
  ext n
  rcases n with _ | n
  · simp [OMA.S_mo_255310.fibSeries]
  rcases n with _ | n
  · simp [OMA.S_mo_255310.fibSeries]
  · simp [OMA.S_mo_255310.fibSeries, coeff_X, Nat.add_comm 2 n, Nat.add_comm 1 n,
      Nat.fib_add_two, Nat.cast_add] <;> ring