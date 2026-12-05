import OMAStatements.S_mo_467642
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467642.main := by
  refine ⟨?_, by decide⟩
  first
    | decide
    | norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]
