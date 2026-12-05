import OMAStatements.S_oeis_a101248
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a101248.main := by
  refine ⟨1, Filter.Eventually.of_forall fun N => ?_⟩
  simp
