import OMAStatements.S_oeis_a289106
import Mathlib

open OMA.S_oeis_a289106 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289106.main) := by
  intro h
  have e : Nat.nth (fun i => W i = 1) 3 = 16 :=
    Nat.nth_count (p := fun i => W i = 1) (n := 16) (by decide +kernel)
  have t := (h.2 4 le_rfl).2
  norm_num [a,e] at t
