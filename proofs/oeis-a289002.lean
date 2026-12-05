import OMAStatements.S_oeis_a289002
import Mathlib

open OMA.S_oeis_a289002 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289002.main) := by
  rintro ⟨m,_,_,h⟩
  have e : Nat.nth (fun i => W i = 0) 1 = 1 :=
    Nat.nth_count (p := fun i => W i = 0) (n := 1) (by decide)
  have t := (h 2 (by decide)).2
  norm_num [a,e] at t
