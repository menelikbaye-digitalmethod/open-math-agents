import OMAStatements.S_mo_42046
import Mathlib

/-!
# `b^m` divides `n!` when `b^m ≤ n`

A positive integer `k ≤ n` is one of the factors of `n!`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_42046.main := by
  intro b m n hb h
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (Nat.pow_pos (by omega)) h)
