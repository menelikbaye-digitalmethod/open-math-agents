import OMAStatements.S_oeis_a134357

open OMA.S_oeis_a134357 in
theorem OMA.solution : type_of% @OMA.S_oeis_a134357.main := by
  rintro (_ | m) h
  · omega
  rw [show 6 * (m + 1) - 2 = 2 * (m + 1) + (4 * m + 2) by omega,
    show 4 * (m + 1) - 1 = 2 * (m + 1) + (2 * m + 1) by omega, Nat.cast_add_choose,
    Nat.cast_add_choose, show 2 * (m + 1) + (4 * m + 2) = 6 * m + 3 + 1 by ring,
    show 2 * (m + 1) + (2 * m + 1) = 4 * m + 3 by ring, Nat.factorial_succ]
  simp [a005156, Finset.prod_range_succ]
  field_simp
  ring
