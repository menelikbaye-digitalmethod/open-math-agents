import OMAStatements.S_mo_106501
import Mathlib

open OMA.S_mo_106501 in
theorem OMA.solution : type_of% @OMA.S_mo_106501.main := by
  rintro ⟨s, hs, hm⟩
  let t : Fibre := ![0, 1]
  have ht : fibreCup t t = 0 := by ext i; fin_cases i <;> norm_num [t, fibreCup]
  have h0 : s t 0 = 0 := congrFun (hs t) 0
  have h3 : s t 3 = 1 := congrFun (hs t) 1
  have h := hm t t
  rw [ht, map_zero] at h
  have h2 := congrFun h 2
  have h4 := congrFun h 4
  norm_num [cup, h0, h3] at h2 h4
  change 0 = s t 1 * s t 1 at h2
  change 0 = s t 1 + s t 1 + 1 at h4
  rcases mul_eq_zero.mp h2.symm with hz | hz <;> rw [hz] at h4 <;> norm_num at h4
