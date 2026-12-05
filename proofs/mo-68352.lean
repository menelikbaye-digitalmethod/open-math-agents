import OMAStatements.S_mo_68352
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_68352.main := by
  intro R _ M _ _
  constructor
  · intro h X Y _ _ _ _ f hf
    obtain ⟨I, i, p, hp⟩ := h X
    let c (j : I) := (LinearMap.proj j).comp i
    choose g hg using fun j : I => hf (c j)
    refine ⟨p.comp (LinearMap.pi g), ?_⟩
    have he : (LinearMap.pi g).comp f = i := by
      ext x j
      exact LinearMap.congr_fun (hg j) x
    rw [LinearMap.comp_assoc, he, hp]
  · intro h X _ _
    let I := X →ₗ[Rᵐᵒᵖ] M
    let e : X →ₗ[Rᵐᵒᵖ] (I → M) := LinearMap.pi (fun g : I => g)
    refine ⟨I, e, h X (I → M) e ?_⟩
    intro g
    exact ⟨LinearMap.proj g, rfl⟩
