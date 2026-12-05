import OMAStatements.S_oeis_a288934
import Mathlib

open OMA.S_oeis_a288934 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288934.main) := by
  intro h
  have t := (h.2 1 le_rfl).2
  norm_num [a,Nat.nth_zero_of_zero (p := fun i => W i = 1) (by decide)] at t
