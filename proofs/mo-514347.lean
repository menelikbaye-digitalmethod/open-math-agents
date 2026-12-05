import OMAStatements.S_mo_514347
import Mathlib
open CategoryTheory Opposite OMA.S_mo_514347
theorem OMA.solution : type_of% @OMA.S_mo_514347.main := by
  let C := Discrete Unit
  let K : Coverage C :=
    { coverings := fun _ => ∅
      pullback := by intros X Y f S h; exact False.elim h }
  let P : Cᵒᵖ ⥤ Type := (Functor.const Cᵒᵖ).obj Unit
  let X : C := ⟨()⟩
  refine ⟨C, inferInstance, K, P, X, ?_⟩
  intro E
  refine ⟨fun f => ?_⟩
  have q := f ()
  induction q using Quotient.inductionOn with
  | h a => exact a.covering
