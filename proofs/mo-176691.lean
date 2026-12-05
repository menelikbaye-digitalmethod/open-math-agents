import OMAStatements.S_mo_176691
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_176691.main := by
  refine ⟨fun s => by simpa using (hasDerivAt_id s).const_sub 1, fun s hs => ?_⟩
  have h : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  field_simp
  ring
