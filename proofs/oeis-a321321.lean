import OMAStatements.S_oeis_a321321
import Mathlib

open OMA.S_oeis_a321321

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321321.main) := by
  intro h
  have ht : IsTerm 87 := by
    unfold IsTerm
    constructor
    · norm_num
    · decide +kernel
  have hh := h 87 ht (by decide) (by decide)
  have hw : (Nat.digits 2 87).sum = 5 := by decide +kernel
  omega