import OMAStatements.S_mo_369542
import Mathlib
open scoped TensorProduct
open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_369542.main := by
  intro A B _ _ _ _ N _ _ _ _ P Q T _ _ _ _ _ _ d e h
  exact Module.Flat.lTensor_exact _ h
