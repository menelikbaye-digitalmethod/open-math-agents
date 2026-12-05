import OMAStatements.S_mo_476596

theorem OMA.solution : type_of% @OMA.S_mo_476596.main := by
  let e := Denumerable.eqv ℚ
  have he : Computable (e : ℚ → ℕ) := Computable.encode
  refine ⟨e, he, e.surjective, ?_⟩
  intro f hf
  refine ⟨fun p => f (e p.1, e p.2.1, e p.2.2.1, e p.2.2.2), hf.comp ?_, by intros; rfl, ?_⟩
  · exact (he.comp Computable.fst).pair
      (((he.comp Computable.fst).pair
        (((he.comp Computable.fst).pair (he.comp Computable.snd)).comp Computable.snd)).comp
        Computable.snd)
  · symm
    exact e.forall_congr fun _ => e.exists_congr fun _ =>
      e.forall_congr fun _ => e.exists_congr fun _ => Iff.rfl
