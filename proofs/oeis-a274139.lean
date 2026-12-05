import OMAStatements.S_oeis_a274139
import Mathlib.Tactic

open OMA.S_oeis_a274139
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a274139.main) := by
  intro h
  have h2 := h 2 (by norm_num)
  norm_num [a, oddPart,
    b, Finset.sum_range_succ] at h2