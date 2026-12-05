import OMAStatements.S_mo_357098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357098.main := fun _ _ _ _ _ hχ hψ =>
  gaussSum_mul_gaussSum_eq_card hχ hψ
