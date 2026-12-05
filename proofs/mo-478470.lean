import OMAStatements.S_mo_478470
import Mathlib

open OMA.S_mo_478470

theorem OMA.solution : type_of% @OMA.S_mo_478470.main := by
  rintro ⟨C, m, ⟨u, hu, hU⟩, ⟨o, ho, hO⟩, hs, hE⟩
  obtain ⟨s, hset, hS⟩ := hs u hu
  have hus : m u s := (hS u).2 rfl
  have hsu : m s u := (hU s).2 hset
  have hcl : ∀ z, Closure m u z ↔ Closure m s z := fun z =>
    ⟨fun h => h.head hus, fun h => h.head hsu⟩
  have hi : ClosureIso m u s := by
    let e : {z // Closure m u z} ≃ {z // Closure m s z} :=
      { toFun := fun z => ⟨z.val, (hcl z.val).1 z.property⟩
        invFun := fun z => ⟨z.val, (hcl z.val).2 z.property⟩
        left_inv := fun z => Subtype.ext rfl
        right_inv := fun z => Subtype.ext rfl }
    exact ⟨e, fun a b => Iff.rfl⟩
  have he := hE u s hu hset hi
  have hou := (hU o).2 ho
  have hos : m o s := he ▸ hou
  have hoe := (hS o).1 hos
  exact hO o (hoe ▸ hou)
