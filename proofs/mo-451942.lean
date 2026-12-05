import OMAStatements.S_mo_451942
import Mathlib
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_451942.main := by
  intro Q S _ _ _ L R _ _ _ a sep T
  have inj (A B : Q) (f : A ⟶ B) [IsIso (L.map f)] (Y : S) :
      Function.Injective (fun g : B ⟶ R.obj Y => f ≫ g) := by
    intro g h eq
    apply (a.homEquiv B Y).symm.injective
    apply (cancel_epi (L.map f)).1
    simpa only [← a.homEquiv_naturality_left_symm] using
      congrArg (a.homEquiv A Y).symm eq
  constructor
  · rintro ⟨Y, ⟨i⟩⟩ A B f mf ef
    haveI : Epi (L.map f) := ⟨by
      intro X g h eq
      apply (a.homEquiv B X).injective
      apply (cancel_epi f).1
      simpa only [← a.homEquiv_naturality_left] using
        congrArg (a.homEquiv A X) eq⟩
    haveI : IsIso (L.map f) := isIso_of_mono_of_epi (L.map f)
    constructor
    · intro g h eq
      exact (cancel_epi f).1 eq
    · intro g
      let q := (a.homEquiv A Y).symm (g ≫ i.hom)
      let x := a.homEquiv B Y (inv (L.map f) ≫ q)
      refine ⟨x ≫ i.inv, ?_⟩
      change f ≫ x ≫ i.inv = g
      rw [← Category.assoc]
      dsimp only [x]
      rw [← a.homEquiv_naturality_left]
      simp [q]
  · intro coarse
    let f : T ⟶ R.obj (L.obj T) := a.unit.app T
    haveI : IsIso (L.map f) := by dsimp [f]; apply isIso_of_mono_of_epi
    haveI : Epi f := ⟨by
      intro Z g h eq
      apply (cancel_mono (a.unit.app Z)).1
      apply inj _ _ f (L.obj Z)
      simpa only [← Category.assoc] using
        congrArg (fun z => z ≫ a.unit.app Z) eq⟩
    obtain ⟨g, hg⟩ := (coarse T (R.obj (L.obj T)) f (sep T) inferInstance).2 (𝟙 T)
    change f ≫ g = 𝟙 T at hg
    refine ⟨L.obj T, ⟨⟨f, g, hg, ?_⟩⟩⟩
    apply (cancel_epi f).1
    rw [← Category.assoc, hg]
    exact (Category.id_comp f).trans (Category.comp_id f).symm
