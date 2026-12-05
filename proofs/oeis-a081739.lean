import OMAStatements.S_oeis_a081739

-- Credit: @uchiha-asha

theorem OMA.solution : type_of% @OMA.S_oeis_a081739.main := fun n _ => by
  unfold S_oeis_a081739.a S_oeis_a081739.b
  field_simp
  ring
