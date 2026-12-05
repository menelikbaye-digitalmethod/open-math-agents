import OMAStatements.S_oeis_a392059
import Mathlib

open OMA.S_oeis_a392059
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392059.main) := fun h => by
  have : a 1 = 1 := by norm_num [a, Nat.primesLE]
  obtain ⟨z, hz⟩ := (this ▸ (h 1 one_pos).1).2 0
  have r := congrArg Zsqrtd.re hz
  have i := congrArg Zsqrtd.im hz
  simp [falling, imaginaryUnit] at r i
  omega
