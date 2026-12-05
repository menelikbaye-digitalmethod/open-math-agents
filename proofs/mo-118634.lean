import OMAStatements.S_mo_118634
import Mathlib

open OMA.S_mo_118634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118634.main) := by
  rintro ⟨m, _, uniq⟩
  let x : Split := ⟨16, 0, 14, 0⟩
  let y : Split := ⟨15, 1, 13, 1⟩
  have hx : x = m := uniq x (by
    intro h
    simp [x, lifted, observed, inclusion])
  have hy : y = m := uniq y (by
    intro h
    have hs := Equiv.Perm.mem_alternatingGroup.mp h.1.property
    simp [y, lifted, observed, inclusion, hs])
  have hh := congrArg Split.a1p (hx.trans hy.symm)
  norm_num [x,y] at hh
