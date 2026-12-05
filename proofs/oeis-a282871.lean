import OMAStatements.S_oeis_a282871
-- Credit: @LordMike. Shortened from the proof by @romechenko.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282871.main) := fun H => by
  have h := H.2.2 6 (by omega); revert h; decide
