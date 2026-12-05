import OMAStatements.S_mse_123313
import Mathlib

open OMA.S_mse_123313

theorem OMA.solution : type_of% @OMA.S_mse_123313.main := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · unfold horizontal vertical; decide +kernel
  · unfold separated; decide +kernel
