import OMAStatements.S_oeis_a002716

open OMA.S_oeis_a002716 in
theorem OMA.solution : type_of% @OMA.S_oeis_a002716.main := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [a, mul_add, pow_succ, pow_mul, ih]
    ring
