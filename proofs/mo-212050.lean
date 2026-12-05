import OMAStatements.S_mo_212050
import Mathlib

open OMA.S_mo_212050

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212050.main) := by
  intro h
  have hm := (h (1, 0)).2 (by norm_num [intersection])
  rw [connectedComponent_eq_singleton] at hm
  have he : ((1, 0) : QuadricPic) = 0 := hm
  have := congrArg Prod.fst he
  norm_num at this
