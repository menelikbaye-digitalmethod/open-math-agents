import OMAStatements.S_oeis_a338998
import Mathlib

/-!
The statement as formalized fails at the instance n = 0, y = 29.
The file instantiates the statement there and the kernel evaluates the closed proposition.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a338998.main) := by
  intro h
  have h' := h 0 29
  revert h'
  decide +kernel
