import OMAStatements.S_mo_476950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hf hg hfg
  have hf' : ∀ x, f (f x) = f x := fun x => by
    simpa using congrArg (fun h : sSupHom X X => h x) hf
  have hg' : ∀ x, g (g x) = g x := fun x => by
    simpa using congrArg (fun h : sSupHom X X => h x) hg
  have hfg' : ∀ x, f (g x) = g (f x) := fun x => by
    simpa using congrArg (fun h : sSupHom X X => h x) hfg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [sSupHom.comp_apply]
    rw [← hfg' (g x), hf', hg']
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      simp only [sSupHom.comp_apply, Set.mem_ofPred_eq]
      refine ⟨hf' _, ?_⟩
      rw [← hfg', hg']
    · rintro ⟨h1, h2⟩
      exact ⟨x, by simp [h1, h2]⟩
  · ext x
    simp only [sSupHom.comp_apply]
    rw [hfg', hf', hfg']
  · ext x
    simp only [sSupHom.comp_apply]
    rw [hg']
  · intro Y _ q
    constructor
    · rintro ⟨h1, h2⟩
      ext x
      have e1 := congrArg (fun h : sSupHom X Y => h (g x)) h1
      have e2 := congrArg (fun h : sSupHom X Y => h x) h2
      simp only [sSupHom.comp_apply] at e1 e2 ⊢
      rw [e1, e2]
    · intro h
      have e : ∀ x, q (f (g x)) = q x := fun x => by
        simpa using congrArg (fun h : sSupHom X Y => h x) h
      constructor
      · ext x
        simp only [sSupHom.comp_apply]
        rw [← e (f x), ← hfg' x, hf', e]
      · ext x
        simp only [sSupHom.comp_apply]
        rw [← e (g x), hg', e]
