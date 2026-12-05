import OMAStatements.S_oeis_a001354

-- Shortened by @krezojh.
theorem OMA.solution : type_of% @OMA.S_oeis_a001354.main := by
  rintro (_ | n) h
  · omega
  clear h
  induction n
  decide
  grind [S_oeis_a001354.coordination, Nat.fib_add_two]
