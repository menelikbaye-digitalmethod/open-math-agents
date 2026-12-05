-- Credit: @zhibuzhibu
import OMAStatements.S_mo_160935

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_160935.main := by
  intro X _ A B f
  constructor
  · intro hd
    let F : A ⟶ B :=
      { f := f
        comm' := by
          intro i j hij
          change i + 1 = j at hij
          subst j
          exact hd i }
    refine ⟨F, fun _ => rfl, ?_⟩
    intro n
    refine ⟨Preadditive.rightComp _ ((DerivedCategory.Q.map F)⟦n⟧'), ?_⟩
    intro a
    rfl
  · rintro ⟨F, hf, _⟩ i
    have hc := F.comm i (i + 1)
    rw [hf i, hf (i + 1)] at hc
    exact hc
