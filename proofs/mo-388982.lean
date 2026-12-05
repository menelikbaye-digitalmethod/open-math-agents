import OMAStatements.S_mo_388982
import Mathlib

open OMA.S_mo_388982

theorem OMA.solution : type_of% @OMA.S_mo_388982.main := by
  intro M m x h8 h
  have h1 : x ^ 2 % 8 = (m ^ 2 + 2) % 8 := Nat.ModEq.of_dvd h8 h
  have hx : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := Nat.pow_mod x 2 8
  have hm : (m ^ 2 + 2) % 8 = ((m % 8) ^ 2 % 8 + 2) % 8 := by
    rw [Nat.add_mod, Nat.pow_mod]
  rw [hx, hm] at h1
  have := Nat.mod_lt x (by norm_num : 8 > 0)
  have := Nat.mod_lt m (by norm_num : 8 > 0)
  interval_cases (x % 8) <;> interval_cases (m % 8) <;> simp_all
