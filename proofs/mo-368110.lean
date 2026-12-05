import OMAStatements.S_mo_368110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368110.main := by
  intro p hp
  rw [Nat.totient_prime hp]
