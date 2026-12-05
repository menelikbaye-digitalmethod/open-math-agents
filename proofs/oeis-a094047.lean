import OMAStatements.S_oeis_a094047

theorem OMA.solution : type_of% @OMA.S_oeis_a094047.main := by
  rintro a - - - h (_|_|_|_|_|_|k) hn
  iterate 6 omega
  linear_combination (norm := (simp [Nat.factorial]; ring)) h (k+6) (by simp) + (k+3) * h (k+5) (by simp) - (k+2) * h (k+4) (by simp)
