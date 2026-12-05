import OMAStatements.S_mo_44517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_44517.main := by
  rintro a ⟨b,r⟩ ⟨f,h⟩
  have s x : a 1 x = x := by simpa [Finset.sum_range_succ,b] using r 0 x
  have e : f 3 1 = 4 := by simpa [Finset.sum_range_succ,b,s] using h 1 3 1 (by decide)
  have t := h 2 3 1 (by decide)
  rw [e] at t
  rw [r 1 4] at t
  norm_num [Finset.sum_range_succ,Nat.choose,b,s] at t
  rw [r 1 3,r 1 1] at t
  norm_num [Finset.sum_range_succ,Nat.choose,b,s] at t
