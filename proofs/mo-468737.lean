import OMAStatements.S_mo_468737
import Mathlib

open OMA.S_mo_468737

theorem primes_eq : primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] := by
  unfold primes
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_468737.main := by
  unfold encoded
  rw [primes_eq]
  decide +kernel
