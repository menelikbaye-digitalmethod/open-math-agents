import OMAStatements.S_mo_464486

/-!
# mo-464486: the best score is `6`, attained at `(yes, no) = (2, 2)`

A finite check over the `5 × 5` guesses and `3 × 3` steps (`decide`).
-/

-- Problem: MathOverflow 464486
-- Credit: @SulkBash

theorem OMA.solution : type_of% @OMA.S_mo_464486.main := by
  decide
