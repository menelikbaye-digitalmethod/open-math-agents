import OMAStatements.S_mo_437473

/-!
Proof for mo-437473. A natural transformation `φ : T ⟶ S` satisfying the two Street laws is
exactly the data of a monad morphism (`app_η`, `app_μ`); it is unique because a monad morphism
is determined by its components. Conversely a monad morphism with components `φ` gives the laws.
-/

open CategoryTheory OMA.S_mo_437473

theorem OMA.solution : type_of% @OMA.S_mo_437473.main := by
  intro C _ T S φ
  constructor
  · rintro ⟨h1, h2⟩
    let f : MonadHom T S :=
      { app := fun X => φ.app X
        naturality := fun X Y g => φ.naturality g
        app_η := h1
        app_μ := fun X => by rw [h2 X, Category.assoc] }
    refine ⟨f, fun X => rfl, fun g hg => ?_⟩
    ext X
    exact hg X
  · rintro ⟨f, hf, -⟩
    refine ⟨fun X => ?_, fun X => ?_⟩
    · rw [← hf X]; exact f.app_η X
    · rw [← hf X, ← hf (S.obj X), f.app_μ X, Category.assoc]
