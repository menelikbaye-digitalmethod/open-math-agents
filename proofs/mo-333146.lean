import OMAStatements.S_mo_333146
import Mathlib

open OMA.S_mo_333146

theorem OMA.solution : type_of% @OMA.S_mo_333146.main := by
  intro p k hk
  refine ⟨?_, by ring⟩
  simp only [f, sub_neg_eq_add]
  rw [pow_succ, hk.neg_one_pow]
  ring
