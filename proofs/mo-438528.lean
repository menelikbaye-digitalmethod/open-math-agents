import OMAStatements.S_mo_438528
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_438528.main := by
  intro C _ A B hA_id hA_comp _ _
  constructor
  · intro h X Y g hBg
    simpa using h (𝟙 X) g (hA_id X) hBg
  · intro h X Y Z f g hAf hBg
    exact hA_comp f g hAf (h g hBg)
