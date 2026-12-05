import OMAStatements.S_mo_403198
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403198.main := by
  refine ⟨1, one_pos, ?_, by norm_num⟩
  rw [Nat.cast_one, Real.lt_log_iff_exp_lt (by norm_num)]
  exact lt_trans Real.exp_one_lt_d9 (by norm_num)
