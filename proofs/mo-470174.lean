import OMAStatements.S_mo_470174
import Mathlib
open CategoryTheory Opposite
theorem OMA.solution : type_of% @OMA.S_mo_470174.main := by
  intro C inst F p X Y h
  refine ⟨∑ i, ((-1 : ℤ) ^ i.val) • F.map (h i).op, ?_⟩
  intro T a
  simp [Preadditive.sum_comp, Preadditive.zsmul_comp]
