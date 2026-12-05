import OMAStatements.S_oeis_a060774

theorem OMA.solution : type_of% @OMA.S_oeis_a060774.main := by
  constructor <;> rintro (_|_|_|_|_|m) _ <;> (try omega) <;> qify <;> push_cast (disch := omega) [OMA.S_oeis_a060774.a, if_neg, Nat.cast_choose, mul_add, Nat.factorial, Nat.sub_add_comm] <;> field_simp <;> ring
