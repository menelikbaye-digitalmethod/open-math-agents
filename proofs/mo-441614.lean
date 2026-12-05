import OMAStatements.S_mo_441614

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_441614.main := by
  intro C _
  refine ⟨?_, inferInstance⟩
  refine @Idempotents.functor_category_isIdempotentComplete _ _ _ _ ?_
  exact (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).mpr
    (fun _ _ _ => inferInstance)
