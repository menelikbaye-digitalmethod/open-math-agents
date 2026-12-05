import OMAStatements.S_mo_321906
import Mathlib

open OMA.S_mo_321906

theorem OMA.solution : type_of% @OMA.S_mo_321906.main := by
  intro R _ _
  let x : Bool → R := fun v => if v then 1 else 0
  let y : Arrow → R := fun a => if a = Arrow.step then 1 else 0
  constructor
  · rintro ⟨m, h⟩
    have hf := congrFun (h x y) false
    have ht := congrFun (h x y) true
    change -(m x y Arrow.step) = (0 : R) * -(1 : R) at hf
    change m x y Arrow.step = (1 : R) * 1 at ht
    rw [ht] at hf
    simpa using hf
  · intro h
    have ht := congrFun (h y y) true
    change (0 : R) * 1 + 1 * 0 = 1 * 1 at ht
    simpa using ht
