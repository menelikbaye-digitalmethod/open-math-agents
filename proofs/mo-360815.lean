import OMAStatements.S_mo_360815
import Mathlib

open OMA.S_mo_360815

theorem OMA.solution : type_of% @OMA.S_mo_360815.main := by
  classical
  intro S
  refine ⟨fun a b c => if ((a^2 - b^2 + 1)/2, (a^2 - c^2 + 1)/2) ∈ S then 0 else 1, ?_⟩
  ext p
  rcases p with ⟨x,y⟩
  simp only [Set.mem_setOf_eq, distance, sub_zero, Real.sq_sqrt (by positivity : 0 ≤ x^2 + y^2), Real.sq_sqrt (by positivity : 0 ≤ (x-1)^2 + y^2), Real.sq_sqrt (by positivity : 0 ≤ x^2 + (y-1)^2)]
  ring_nf
  simp
