import OMAStatements.S_mo_212276
import Mathlib

open OMA.S_mo_212276

theorem OMA.solution : type_of% @OMA.S_mo_212276.main := by
  refine ⟨by decide, ?_⟩
  intro a b c d hab hac had hbc hbd hcd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all <;> decide
