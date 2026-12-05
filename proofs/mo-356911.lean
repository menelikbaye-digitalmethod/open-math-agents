import OMAStatements.S_mo_356911
import Mathlib
open CategoryTheory OMA.S_mo_356911
private theorem square_ext {I J : Type*} {A : I → Cat} {B : J → Cat}
    {P Q : MirrorPair A B} {f g : Square P Q}
    (hl : f.left = g.left) (hr : f.right = g.right)
    (hc : ∀ X, f.comparison.hom.app X ≫ eqToHom (congrArg (fun L : A P.complex ⥤ A Q.complex => Q.mirror.functor.obj (L.obj X)) hl) =
        eqToHom (congrArg (fun R : B P.symplectic ⥤ B Q.symplectic => R.obj (P.mirror.functor.obj X)) hr) ≫ g.comparison.hom.app X) : f = g := by
  cases f with
  | mk fl fr fc =>
    cases g with
    | mk gl gr gc =>
      dsimp at hl hr
      subst gl
      subst gr
      congr 1
      apply Iso.ext
      ext X
      simpa using hc X

theorem OMA.solution : type_of% @OMA.S_mo_356911.main := by
  intro I J A B
  refine ⟨{ squareStruct A B with id_comp := ?_, comp_id := ?_, assoc := ?_ }, rfl⟩
  · intro P Q f
    change squareComp (squareId P) f = f
    refine square_ext (f := squareComp (squareId P) f) (g := f)
      (Functor.id_comp f.left) (Functor.id_comp f.right) ?_
    intro X
    simp [squareComp, squareId]
    exact (Category.id_comp _).symm
  · intro P Q f
    change squareComp f (squareId Q) = f
    refine square_ext (f := squareComp f (squareId Q)) (g := f)
      (Functor.comp_id f.left) (Functor.comp_id f.right) ?_
    intro X
    simp [squareComp, squareId]
    exact (Category.id_comp _).symm
  · intro P Q R S f g h
    change squareComp (squareComp f g) h = squareComp f (squareComp g h)
    apply square_ext (Functor.assoc ..) (Functor.assoc ..)
    intro X
    simp [squareComp] <;> erw [eqToHom_refl, Category.id_comp]
