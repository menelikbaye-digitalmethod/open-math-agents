import OMAStatements.S_mo_244457
import Mathlib

open OMA.S_mo_244457

theorem OMA.solution : type_of% @OMA.S_mo_244457.main := by
  intro F k x v
  have hx : F x = 0 := Subsingleton.eq_zero _
  cases k with
  | zero => simp [ch]
  | succ k => simp [ch, List.ofFn_succ, hx]
