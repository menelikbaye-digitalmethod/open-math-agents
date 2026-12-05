import OMAStatements.S_mo_187396
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187396.main := fun n _ => ⟨by norm_num, by simp [Finset.sum_range_succ']; field_simp; ring, fun p => by simp [Finset.sum_range_succ]; ring⟩
