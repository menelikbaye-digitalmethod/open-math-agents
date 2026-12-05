import OMAStatements.S_mo_261128
import Mathlib

open OMA.S_mo_261128

theorem OMA.solution : type_of% @OMA.S_mo_261128.main := by
  refine ⟨by decide, by decide, Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)), by decide, by decide,
    Or.inl ⟨?_, ?_⟩⟩
  · intro i; fin_cases i <;> rfl
  · intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
  · intro i; fin_cases i <;> rfl
  · intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
