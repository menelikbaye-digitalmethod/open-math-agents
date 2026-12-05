import OMAStatements.S_mo_363176
import Mathlib
universe u
open CategoryTheory
private theorem notLocallySmallPresheaves :
    ¬ LocallySmall.{u} ((Discrete (Type u))ᵒᵖ ⥤ Cat.{u,u}) := by
  classical
  intro h
  let B := Cat.of (Discrete (ULift.{u} Bool))
  let D : Discrete (Type u) ⥤ Cat.{u,u} := Discrete.functor (fun _ => B)
  let F := (Discrete.opposite (Type u)).functor ⋙ D
  let e : Type u → (F ⟶ F) := fun X =>
    Functor.whiskerLeft (Discrete.opposite (Type u)).functor
      (Discrete.natTrans (fun i =>
        (Functor.const _ |>.obj (Discrete.mk (ULift.up (decide (i.as = X))))).toCatHom))
  have he : Function.Injective e := by
    intro X Y hXY
    have hh := congrArg (fun t : F ⟶ F => ((t.app (Opposite.op (Discrete.mk X))).toFunctor.obj (Discrete.mk (ULift.up true))).as.down) hXY
    change decide (X = X) = decide (X = Y) at hh
    simpa using hh
  haveI : Small.{u} (F ⟶ F) := @LocallySmall.hom_small _ _ h F F
  exact not_small_type.{u,u} (small_of_injective he)

theorem OMA.solution : type_of% @OMA.S_mo_363176.main := by
  refine ⟨inferInstance, notLocallySmallPresheaves, ?_⟩
  intro h
  obtain ⟨κ, hκ, hacc⟩ := h.exists_cardinal
  exact notLocallySmallPresheaves hacc.toHasCardinalFilteredGenerator.toLocallySmall
