import OMAStatements.S_mo_508524
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_508524.main := by
  first
    | exact Real.tendsto_harmonic_sub_log
    | simpa using Real.tendsto_harmonic_sub_log
