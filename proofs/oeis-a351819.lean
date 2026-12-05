import OMAStatements.S_oeis_a351819
import Mathlib

-- Disproof of the second conjunct at k = 1, n = 2: subparts 2 1 is positive (the staircase of
-- width 1 is always active), while (2 - firstRow 1) % 5 = 1 is not 0.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a351819.main) := by
  intro h
  have h2 := (h.2 1 2 le_rfl (by decide)).mp (by decide)
  revert h2
  decide
