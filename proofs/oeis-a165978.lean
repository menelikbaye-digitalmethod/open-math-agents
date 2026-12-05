import OMAStatements.S_oeis_a165978
import Mathlib

/-!
The statement as formalized fails at the instance m = 57, n = 36.
The file instantiates the statement there and the kernel evaluates the closed proposition.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a165978.main) := by
  intro h
  have h' := h 57 36
  revert h'
  decide +kernel
