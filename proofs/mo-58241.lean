import OMAStatements.S_mo_58241
import Mathlib

open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_58241.main) := by
  intro h
  have H := h 2 !![1/2,1/2;1/6,5/6] ?_ ?_ ⟨1,?_⟩ (1/3) ![3,-1] (by simp)
    (by ext i; fin_cases i <;> simp [mulVec,dotProduct] <;> norm_num) 0 1
  all_goals norm_num [Fin.forall_fin_two,mulVec,dotProduct,Fin.sum_univ_two,pow_two,mul_apply] at *
