import OMAStatements.S_mo_363806

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_363806.main := by
  let A : Discrete PUnit := ⟨PUnit.unit⟩
  let F : Discrete PUnit ⥤ Type := (Functor.const _).obj Empty
  let ι : F ⟶ coyoneda.obj (Opposite.op A) :=
    { app := fun _ => TypeCat.ofHom Empty.elim
      naturality := fun _ _ _ => by ext x; exact x.elim }
  have terminal : IsTerminal A :=
    IsTerminal.ofUniqueHom (fun X => eqToHom (Subsingleton.elim X A))
      (fun _ _ => Subsingleton.elim _ _)
  refine ⟨A, F, ι, fun _ x => x.elim, ⟨?_⟩, ?_⟩
  · exact
      { preimage := fun {X Y} _ => eqToHom (Subsingleton.elim X Y)
        map_preimage := fun _ => by ext x; exact x.elim
        preimage_map := fun _ => Subsingleton.elim _ _ }
  · intro h
    exact (terminal.isTerminalObj F A).from PUnit PUnit.unit |>.elim
