import OMAStatements.S_mo_271267
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_271267.main := by
  intro M _ _ a b c d
  rw [decide_eq_true_eq, Localization.mk_eq_mk_iff]
  simp [Localization.r_iff_exists, mul_comm, mul_left_comm, mul_assoc]
  simp [← mul_assoc]
