import OMAStatements.S_mo_308563

-- Credit: @menelikbaye-digitalmethod

open CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308563.main) := by
  intro h
  let P : (Fin 2)ᵒᵖ ⥤ Cat.{0,0} := yoneda.obj (0 : Fin 2) ⋙ typeToCat
  let H := CategoryTheory.Prod.snd (Fin 2)ᵒᵖ (Fin 2)
  let X : (Fin 2)ᵒᵖ × Fin 2 := (Opposite.op 0, 0)
  let Y : (Fin 2)ᵒᵖ × Fin 2 := (Opposite.op 0, 1)
  let arrow : X ⟶ Y := (𝟙 _, homOfLE (by decide : (0 : Fin 2) ≤ 1))
  obtain ⟨F⟩ := h (Fin 2) P H X Y arrow
  let impossible : (1 : Fin 2) ⟶ 0 := (F.obj (Discrete.mk (𝟙 (0 : Fin 2)))).as
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom impossible)
