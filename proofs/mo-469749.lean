import OMAStatements.S_mo_469749
import Mathlib

open OMA.S_mo_469749 in
theorem OMA.solution : type_of% @OMA.S_mo_469749.main := by
  refine ⟨-1, ?_⟩
  rintro ⟨u, hu⟩
  change Real.exp u.1 = -1 at hu
  linarith [Real.exp_pos u.1]
