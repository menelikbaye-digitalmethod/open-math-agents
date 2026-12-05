import OMAStatements.S_oeis_a289130
import Mathlib

open OMA.S_oeis_a289130 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289130.main) := by
  intro h
  have e : Nat.nth (fun i => W i = 1) 1 = 5 :=
    Nat.nth_count (p := fun i => W i = 1) (n := 5) (by decide)
  have t := (h.2 2 (by decide)).1
  norm_num [a,e] at t
