import OMAStatements.S_oeis_a262148
open OMA.S_oeis_a262148 in
theorem OMA.solution : type_of% @OMA.S_oeis_a262148.main := fun n => by
  simp [terms, phase, block, Nat.add_div_right]; ring
