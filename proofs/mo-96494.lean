import OMAStatements.S_mo_96494
import Mathlib

open OMA.S_mo_96494

theorem OMA.solution : type_of% @OMA.S_mo_96494.main := by
  intro P V iP iV r G c
  classical
  simp only [afterRule, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [Finset.sum_sub_distrib]
