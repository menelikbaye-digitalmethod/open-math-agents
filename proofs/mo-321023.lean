import OMAStatements.S_mo_321023
import Mathlib

open OMA.S_mo_321023

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321023.main) := by
  intro h
  have := (h (Equiv.Perm (Fin 3)) 6 (by norm_num) (Equiv.swap 0 1)).mp (by decide +kernel)
  have hc := this.1
  rw [Subgroup.mem_center_iff] at hc
  have := hc (Equiv.swap 1 2)
  revert this
  decide +kernel
