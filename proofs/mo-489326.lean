import OMAStatements.S_mo_489326
import Mathlib
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_489326.main := by
  constructor
  · let C := Discrete Unit
    let D := Discrete Bool
    let F : C ⥤ D := (Functor.const C).obj (Discrete.mk false)
    let G : C ⥤ D := (Functor.const C).obj (Discrete.mk true)
    refine ⟨C, D, inferInstance, inferInstance, F, G, ⟨?_⟩⟩
    intro η
    have h : false = true := (η.app (Discrete.mk ())).down.down
    cases h
  · intro C D _ _ F G h
    classical
    letI (x : C) (y : D) : Unique (y ⟶ G.obj x) := Classical.choice (h x y)
    let η : F ⟶ G := { app := fun x => default, naturality := fun _ _ _ => Subsingleton.elim _ _ }
    refine ⟨{ default := η, uniq := ?_ }⟩
    intro θ
    apply NatTrans.ext
    funext x
    exact Subsingleton.elim _ _
