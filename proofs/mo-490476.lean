import OMAStatements.S_mo_490476

open Function in
theorem OMA.solution : type_of% @OMA.S_mo_490476.main := by
  refine ⟨fun h => ?_, fun _ _ _ _ _ =>
    ⟨injective_comp_right_iff_surjective, surjective_comp_right_iff_injective⟩⟩
  nomatch ((h Empty Unit Unit Empty.elim).1.mp (injective_of_subsingleton _) ()).choose
