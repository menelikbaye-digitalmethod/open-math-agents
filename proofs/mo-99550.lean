import OMAStatements.S_mo_99550
import Mathlib

open OMA.S_mo_99550

theorem OMA.solution : type_of% @OMA.S_mo_99550.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hp' hq hq' hn
    exact hn (by omega)
  · decide
  · norm_num [omegaOne, Prod.smul_mk, nsmul_eq_mul]
  · norm_num [omegaOne, Prod.smul_mk, nsmul_eq_mul, dimB2]
  · norm_num [dimB2]
