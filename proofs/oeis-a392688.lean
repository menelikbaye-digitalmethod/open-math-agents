import OMAStatements.S_oeis_a392688
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a392688.main := by
  constructor
  · norm_num [Nat.digits, Nat.digitsAux]
  · intro i hi
    interval_cases i <;> norm_num
